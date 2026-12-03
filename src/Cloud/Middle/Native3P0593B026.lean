import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (593,918,6,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,918,6,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (593,918,7,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,918,7,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,918,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,919,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (593,919,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,919,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,1768559438007110),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LRR : native3View.lookup (593,919,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,919,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (593,919,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (593,919,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (593,919,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (593,919,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,5,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (593,919,6,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,6,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (593,919,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,919,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,919,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-2152720621883098,-1614540466412324)]

def boxR05LL : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-2152720621883098,-1614540466412324)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done) .done))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-2152720621883098,-1614540466412324)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨66368432723381248,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5689161314546688,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR05RL : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR05RLL : Box := [(61310060517579817,62489100142917890),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (593,927,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,927,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,62489100142917890),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨66368432723381248,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5689161314546688,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨66368432723381248,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5689161314546688,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,927,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,1768559438007110),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨28819389873443840,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18334139891460608,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16175436142183936,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8728628130839552,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (593,930,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,1768559438007110),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(1768559438007110,3537118876014220),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,931,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR08LLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2039772595028458),(-1076360310941549,0)]

theorem exactR08LLL : native3View.lookup (593,931,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,931,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(2039772595028458,2719696793371278),(-1076360310941549,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨35277625761627648,[5, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36081736341776384,[7, 1, 11, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨698231934523904,[0, 2, 7, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) (.branch (0,1) .done .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,931,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(0,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (593,937,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,937,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,937,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR10LL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨26917310670718208,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24559209462512640,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12859425065408768,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7721648839288320,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LRL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨26917310670718208,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24559209462512640,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12859425065408768,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7721648839288320,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))) .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨26917310670718208,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24559209462512640,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12859425065408768,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7721648839288320,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,938,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR11LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (593,941,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,941,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR11RLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (593,941,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,941,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (593,941,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,941,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,941,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(10611356628042660,14148475504056880),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,941,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,1768559438007110),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (593,942,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,942,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,1768559438007110),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (593,942,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,942,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨28264011600649984,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7165706489986048,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3465279279731200,[0, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33162596667560704,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,942,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (593,942,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,942,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLR : native3View.lookup (593,942,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,942,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR14LRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (593,942,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,942,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨28264011600649984,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7165706489986048,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3465279279731200,[0, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33162596667560704,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,942,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(0,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR15LLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15LLR : native3View.lookup (593,944,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,944,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(0,3537118876014220),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (593,944,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,944,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RLR : native3View.lookup (593,944,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,944,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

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

theorem source_R15 : hybridView.lookup (593,944,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B026
