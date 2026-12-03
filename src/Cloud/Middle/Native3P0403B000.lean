import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0403B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 1, 9, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 9, 5, 6, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (403,102,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 9, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 9, 5, 6, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (403,102,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 1, 9, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (403,108,0,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.Native3P0403B000
