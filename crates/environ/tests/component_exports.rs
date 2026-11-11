#![cfg(all(feature = "component-model", feature = "compile"))]

use wasmtime_environ::component::{
    Component, ComponentTypesBuilder, Export, GlobalInitializer, Translator,
};
use wasmtime_environ::{ScopeVec, Tunables};

fn translate(wat: &str, omit: bool) -> anyhow::Result<(Component, usize)> {
    let bytes = wat::parse_str(wat)?;
    let tunables = Tunables::default_host();
    let mut validator = wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all());
    let mut types = ComponentTypesBuilder::new(&validator);
    let adapters = ScopeVec::new();
    let mut translator = Translator::new(&tunables, &mut validator, &mut types, &adapters);
    translator.omit_component_exports(omit);
    let (translation, modules) = translator.translate(&bytes)?;
    let starts = modules
        .values()
        .filter(|module| module.start_func.is_some())
        .count();
    Ok((translation.component, starts))
}

#[test]
fn component_exports_require_explicit_opt_in() -> anyhow::Result<()> {
    let wat = r#"(component (component $nested) (export "nested" (component $nested)))"#;
    let error = translate(wat, false).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("exporting a component from the root component")
    );
    let (component, _) = translate(wat, true)?;
    assert_eq!(component.exports.raw_iter().count(), 0);
    Ok(())
}

#[test]
fn omitting_exports_preserves_internal_instantiation_and_start() -> anyhow::Result<()> {
    let (component, starts) = translate(
        r#"(component
            (component $nested
                (core module $module
                    (func $start)
                    (start $start)
                    (func (export "run") (result i32) i32.const 42))
                (core instance $instance (instantiate $module))
                (func (export "run") (result u32)
                    (canon lift (core func $instance "run"))))
            (instance $definitions (export "nested" (component $nested)))
            (alias export $definitions "nested" (component $aliased))
            (instance $instance (instantiate $aliased))
            (export "nested" (component $nested))
            (export "instance" (instance $instance))
            (export "definitions" (instance $definitions)))"#,
        true,
    )?;
    assert_eq!(starts, 1);
    assert_eq!(component.exports.raw_iter().count(), 2);
    assert_eq!(
        component
            .initializers
            .iter()
            .filter(|init| matches!(init, GlobalInitializer::InstantiateModule(..)))
            .count(),
        1
    );
    assert!(
        component
            .export_items
            .values()
            .any(|export| matches!(export, Export::LiftedFunction { .. }))
    );
    Ok(())
}

#[test]
fn omitting_exports_does_not_bypass_validation() {
    assert!(translate(r#"(component (export "missing" (component 0)))"#, true).is_err());
}

#[test]
fn omitting_exports_does_not_allow_component_imports() -> anyhow::Result<()> {
    let source = r#"(component
        (type $component (component))
        (import "nested" (component (type $component))))"#;
    let bytes = wat::parse_str(source)?;
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&bytes)?;
    let error = translate(source, true).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("root-level component imports are not supported")
    );
    Ok(())
}
