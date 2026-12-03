import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0896B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (896,1630,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (896,1630,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 5, 4]⟩,.terminal⟩] (.branch (1,3) .done (.branch (1,0) (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (0,0) .done (.branch (2,0) .done .done)) .done))) .done) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (896,1631,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (896,1631,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR04RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 3, 5, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (896,1694,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (896,1749,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1749,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨3435504220541440,[11, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨17120604141437184,[11, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨51501485675949312,[11, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR05RLR : native3View.lookup (896,1749,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1749,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨3435504220541440,[11, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨17120604141437184,[11, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨51501485675949312,[11, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (896,1749,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR06LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR06LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR06LLR : native3View.lookup (896,1885,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1885,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR06LRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (896,1885,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1885,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (896,1885,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR07LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR07LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR07LLL : native3View.lookup (896,1885,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1885,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR07LLR : native3View.lookup (896,1885,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1885,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR07LRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR07LRL : native3View.lookup (896,1885,4,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1885,4,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR07LRR : native3View.lookup (896,1885,5,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1885,5,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (896,1885,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR08LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR08LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR08LLL : native3View.lookup (896,1893,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR08LLR : native3View.lookup (896,1893,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR08LRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (896,1893,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR08LRR : native3View.lookup (896,1893,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (896,1893,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR09LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 10]⟩,.terminal⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR09LRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (896,1893,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (896,1893,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR10LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR10LLL : native3View.lookup (896,1893,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR10LLR : native3View.lookup (896,1893,6,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,6,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR10LRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR10LRL : native3View.lookup (896,1893,7,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,7,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR10LRR : native3View.lookup (896,1893,8,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1893,8,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (896,1893,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR11LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

theorem exactR11LLL : native3View.lookup (896,1902,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1902,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 5, 10]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR11LRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 5, 10]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 5, 10]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (896,1902,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 10, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 10, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (896,1908,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 10, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 10, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 10, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (896,1908,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 10, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) .done .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 10, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (896,1908,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 10, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 10, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (896,1908,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0896B004
