import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B653
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (768,34743,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34743,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨26669621284773120,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17273002532531200,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨14450531727020032,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨13664438493603584,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,34743,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (768,34743,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34743,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (768,34743,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34743,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨26669621284773120,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17273002532531200,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨14450531727020032,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨13664438493603584,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,34743,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (768,34743,5,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34743,5,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,34743,6,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34743,6,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨26669621284773120,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17273002532531200,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨14450531727020032,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨13664438493603584,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,34743,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨42823015171808768,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14470456843824896,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14764122022294272,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR03LLR : native3View.lookup (768,34746,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34746,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨42823015171808768,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14470456843824896,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14764122022294272,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (768,34746,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34746,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,34746,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR04LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨42823015171808768,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14470456843824896,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14764122022294272,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (768,34746,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34746,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR04RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨42823015171808768,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14470456843824896,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14764122022294272,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (768,34746,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34746,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34746,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨42823015171808768,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14470456843824896,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14764122022294272,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (768,34746,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34746,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,34746,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨42823015171808768,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14470456843824896,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14764122022294272,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (768,34746,5,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34746,5,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34746,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (768,34747,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done))

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (768,34747,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (768,34747,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,34747,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (768,34747,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR08RLR : native3View.lookup (768,34747,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,34747,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (768,34747,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (768,34747,6,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,6,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (768,34747,7,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,7,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,34747,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,8,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,34747,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (768,34747,11,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,11,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (768,34747,12,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,12,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (768,34747,13,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34747,13,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,34747,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR11LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (768,34748,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34748,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,34748,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (768,34748,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34748,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,34748,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,34752,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34752,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,34752,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (768,34752,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34752,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR14RRL : native3View.lookup (768,34752,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34752,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,34752,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,34752,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34752,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (768,34752,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34752,5,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34752,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B653
