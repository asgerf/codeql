enum GenericEnum<T> {
    case novalue
    case value(T)  // $ access=T
}

func testGenericEnum() {
    let intValue = GenericEnum.value(42)  // $ access=GenericEnum access=GenericEnum.value
    let stringValue = GenericEnum<String>.novalue  // $ access=GenericEnum access=String access=GenericEnum.novalue
}

class GenericClass<
    T  // name=GenericClass.T_alias
> {
    typealias T = T  // $ MISSING: access=GenericClass.T_alias $ SPURIOUS: access=GenericClass.T
    typealias X = T  // $ MISSING: access=GenericClass.T_alias $ SPURIOUS: access=GenericClass.T
}

func testGenericClass(_: GenericClass<Int>.T) {}  // $ access=GenericClass access=Int access=GenericClass.T

class AliasScopeBase {
    typealias Inherited = Int  // $ access=Int
}

class AliasScope: AliasScopeBase {  // $ access=AliasScopeBase
    typealias Sibling = String  // $ access=String
    typealias Inherited = AliasScopeBase.Inherited  // $ access=AliasScopeBase access=AliasScopeBase.Inherited
    typealias Copy = Sibling  // $ access=AliasScope.Sibling
    typealias Parameter<T> = T  // $ access=T
    typealias Builtin = [Int]  // $ access=Array access=Int
}

class NestedAliasBase {
    class A {
        class Nested {}
    }
}

class NestedAliasDerived: NestedAliasBase {  // $ access=NestedAliasBase
    typealias A = NestedAliasBase.A  // $ access=NestedAliasBase access=NestedAliasBase.A
}

func testNestedAlias(_: NestedAliasDerived.A.Nested) {}  // $ access=NestedAliasDerived access=NestedAliasDerived.A access=NestedAliasBase.A.Nested
