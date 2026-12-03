import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (270,1480,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1480,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,1480,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (270,1480,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1480,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,1480,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (270,1487,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-22437498545313047),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,1487,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (270,1488,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-24477271140341506,-23117422743655867),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-24477271140341506,-23117422743655867),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-24477271140341506,-23117422743655867),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,1515,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨24019198012642816,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24019198012642560,[11, 4, 7, 2, 5, 1]⟩,.terminal⟩,⟨⟨24019198012642560,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06RRR : native3View.lookup (270,1584,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1584,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,1584,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR07LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨24019198012642816,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24019198012642560,[11, 4, 7, 2, 5, 1]⟩,.terminal⟩,⟨⟨24019198012642560,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR07LRR : native3View.lookup (270,1584,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1584,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,1584,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨36028797018964224,[11, 4, 7, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,1638,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,1644,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR10RLL : native3View.lookup (270,1645,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1645,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR10RLR : native3View.lookup (270,1645,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1645,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10RRL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR10RRR : native3View.lookup (270,1645,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1645,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,1645,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-27196967933712784,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR11LLL : native3View.lookup (270,1738,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1738,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (270,1738,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1738,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,1738,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR12LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR12LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,1783,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (270,1809,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1809,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (270,1809,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1809,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,1809,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨22253874018998528,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨21519908868441344,[2, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨28283811150488064,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (270,1826,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1826,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,1826,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1826,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,1826,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨28218349105095424,[2, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨22280971839051264,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨21558273093781248,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done))) .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (270,1842,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1842,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨28218349105095424,[2, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨22280971839051264,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨21558273093781248,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,1842,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B007
