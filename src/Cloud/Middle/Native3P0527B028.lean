import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(312150740808254927,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR00LLL : native3View.lookup (527,2374,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2374,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done .done)))))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2374,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,2374,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨23650963799070464,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1290400459739648,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5106147847186176,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11869133502464000,[10, 1, 8, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11678361648693248,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨18462586780774400,[10, 1, 11, 5, 9, 0, 2, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,2374,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(311266461089251372,312150740808254927),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LRL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (527,2375,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (527,2375,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,2375,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(311266461089251372,312150740808254927),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (527,2375,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 9]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,2375,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (527,2375,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (527,2375,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LRL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (527,2375,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2375,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR06LLL : native3View.lookup (527,2375,6,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,6,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (527,2375,7,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2375,7,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,2375,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 5, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07LRL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR07LRL : native3View.lookup (527,2380,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR07LRR : native3View.lookup (527,2380,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07RL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07RRL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR07RRL : native3View.lookup (527,2380,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR07RRR : native3View.lookup (527,2380,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,2380,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR08LLL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR08LLL : native3View.lookup (527,2380,4,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,4,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR08LLR : native3View.lookup (527,2380,5,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,5,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR08RLL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR08RLL : native3View.lookup (527,2380,6,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,6,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR08RLR : native3View.lookup (527,2380,7,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,7,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 0 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,2380,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR09LLL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR09LLL : native3View.lookup (527,2380,8,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,8,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR09RLL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR09RLL : native3View.lookup (527,2380,9,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2380,9,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done) .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 0 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,2380,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (527,2383,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2383,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨30807531098445312,[1, 5, 0, 9, 7, 10]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14704326029162752,[10, 1, 8, 5, 0, 9, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26545736910319872,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨30807531098445312,[1, 5, 0, 9, 7, 10]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14704326029162752,[10, 1, 8, 5, 0, 9, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26545736910319872,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨30807531098445312,[1, 5, 0, 9, 7, 10]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14704326029162752,[10, 1, 8, 5, 0, 9, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26545736910319872,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨30807531098445312,[1, 5, 0, 9, 7, 10]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14704326029162752,[10, 1, 8, 5, 0, 9, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26545736910319872,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,2383,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (527,2385,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11LLR : native3View.lookup (527,2385,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11LRL : native3View.lookup (527,2385,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11LRR : native3View.lookup (527,2385,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 4 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11RLL : native3View.lookup (527,2385,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11RLR : native3View.lookup (527,2385,5,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,5,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11RRL : native3View.lookup (527,2385,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11RRR : native3View.lookup (527,2385,7,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,7,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,2385,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12LLL : native3View.lookup (527,2385,8,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,8,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 4, 5, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12LRL : native3View.lookup (527,2385,9,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,9,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12LRR : native3View.lookup (527,2385,10,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,10,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12RLL : native3View.lookup (527,2385,11,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,11,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12RLR : native3View.lookup (527,2385,12,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,12,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12RRL : native3View.lookup (527,2385,13,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,13,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12RRR : native3View.lookup (527,2385,14,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,14,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,2385,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (527,2385,15,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,15,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13LLR : native3View.lookup (527,2385,16,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,16,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13LRL : native3View.lookup (527,2385,17,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,17,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13LRR : native3View.lookup (527,2385,18,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,18,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13RLL : native3View.lookup (527,2385,19,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,19,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13RLR : native3View.lookup (527,2385,20,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,20,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13RRL : native3View.lookup (527,2385,21,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,21,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13RRR : native3View.lookup (527,2385,22,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,22,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,2385,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14LLL : native3View.lookup (527,2385,23,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,23,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14LLR : native3View.lookup (527,2385,24,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,24,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14LRL : native3View.lookup (527,2385,25,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,25,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14LRR : native3View.lookup (527,2385,26,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,26,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14RLL : native3View.lookup (527,2385,27,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,27,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14RLR : native3View.lookup (527,2385,28,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,28,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14RRL : native3View.lookup (527,2385,29,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,29,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14RRR : native3View.lookup (527,2385,30,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2385,30,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,2385,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LLR : native3View.lookup (527,2388,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2388,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RLR : native3View.lookup (527,2388,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2388,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,2388,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B028
