import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(9518938776799473,10198862975142293),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(9518938776799473,10198862975142293),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(9518938776799473,10198862975142293),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(9518938776799473,10198862975142293),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(9518938776799473,10198862975142293),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,7534,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR01LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR01LLL : native3View.lookup (880,7535,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7535,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,7535,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,5305678314021330),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨28513681953737728,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨25577809992415488,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨17966102091774720,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(0,679924198342819),(-8610882487532389,-7534522176590841),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (880,7545,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7545,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,7545,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (880,7566,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7566,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨32244904538553856,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4856524101146112,[6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4286091815163648,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6229169834067456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2227372065325312,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1427909120223744,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20785622563447808,[1, 4, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 1 4 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨32244904538553856,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4856524101146112,[6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4286091815163648,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6229169834067456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2227372065325312,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1427909120223744,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20785622563447808,[1, 4, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 1 4 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,7566,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (880,7569,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7569,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨39328972746508800,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23718399932316928,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8768294996081408,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨241926363020800,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done))))

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨39328972746508800,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23718399932316928,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8768294996081408,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨241926363020800,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨39328972746508800,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23718399932316928,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8768294996081408,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨241926363020800,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,7569,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (880,7571,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7571,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨19396915389335296,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17597848469263616,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13539302549740032,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11047858768655104,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10475668860933888,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨19396915389335296,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17597848469263616,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13539302549740032,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11047858768655104,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10475668860933888,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,7571,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (880,7572,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7572,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (880,7572,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7572,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,7572,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (880,7572,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7572,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (880,7572,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7572,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,7572,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (880,7572,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7572,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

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

def boxR08R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (880,7572,5,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7572,5,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨35181438402657536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27681918309027584,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9194237326242816,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,7572,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR09RLL : native3View.lookup (880,7573,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7573,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,7573,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR10LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR10LLL : native3View.lookup (880,7573,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7573,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR10RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR10RLL : native3View.lookup (880,7573,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7573,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,7573,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR11LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (880,7575,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7575,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨38877604361142272,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13882779426191104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9361002580118528,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2166117351936768,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4413980306739712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3356110011799552,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨38877604361142272,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13882779426191104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9361002580118528,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2166117351936768,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4413980306739712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3356110011799552,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (2,0) .done .done)))))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,7575,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (880,7575,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7575,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨38877604361142272,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13882779426191104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9361002580118528,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2166117351936768,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4413980306739712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3356110011799552,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨38877604361142272,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13882779426191104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9361002580118528,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2166117351936768,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4413980306739712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3356110011799552,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,7575,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (880,7575,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7575,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨38877604361142272,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13882779426191104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9361002580118528,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2166117351936768,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4413980306739712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3356110011799552,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨38877604361142272,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13882779426191104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9361002580118528,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2166117351936768,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4413980306739712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3356110011799552,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨38877604361142272,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13882779426191104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9361002580118528,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2166117351936768,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4413980306739712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3356110011799552,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,7575,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (880,7576,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,7576,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨30888897880347904,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25463774744645888,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8391101517084928,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5576771448032256,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1737048447816960,[6, 2, 7, 10, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨30888897880347904,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25463774744645888,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8391101517084928,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5576771448032256,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1737048447816960,[6, 2, 7, 10, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨30888897880347904,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25463774744645888,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8391101517084928,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5576771448032256,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1737048447816960,[6, 2, 7, 10, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,7576,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨29782031706452480,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26951234435464960,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8129386392392448,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7194941503618048,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨29782031706452480,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 1 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26951234435464960,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8129386392392448,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7194941503618048,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,7579,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B032
