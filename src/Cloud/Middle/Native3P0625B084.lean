import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B084
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR00RRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR00RRL : native3View.lookup (625,4674,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4674,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨37770285379717376,[10, 1, 5, 12, 0, 9, 6, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨11950734852140032,[5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10310555150237184,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6222682335131904,[12, 0, 9, 2, 7, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5803336320701440,[4, 12, 0, 6, 2, 7, 10, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,4674,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(58951981266903670,61310060517579817),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(314803579965265592,316572139403272702),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨37770285379717376,[10, 1, 5, 12, 0, 9, 6, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨11950734852140032,[5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10310555150237184,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6222682335131904,[12, 0, 9, 2, 7, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5803336320701440,[4, 12, 0, 6, 2, 7, 10, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(316572139403272702,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,4674,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR02RLL : native3View.lookup (625,4674,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4674,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨37770285379717376,[10, 1, 5, 12, 0, 9, 6, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨11950734852140032,[5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10310555150237184,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6222682335131904,[12, 0, 9, 2, 7, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5803336320701440,[4, 12, 0, 6, 2, 7, 10, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (2,0) .done .done))))

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR02RRL : native3View.lookup (625,4674,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4674,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR02RRR : native3View.lookup (625,4674,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4674,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,4674,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨37770285379717376,[10, 1, 5, 12, 0, 9, 6, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨11950734852140032,[5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10310555150237184,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6222682335131904,[12, 0, 9, 2, 7, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5803336320701440,[4, 12, 0, 6, 2, 7, 10, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done))))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR03LRL : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨37770285379717376,[10, 1, 5, 12, 0, 9, 6, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨11950734852140032,[5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10310555150237184,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6222682335131904,[12, 0, 9, 2, 7, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5803336320701440,[4, 12, 0, 6, 2, 7, 10, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (2,0) .done .done))))

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨37770285379717376,[10, 1, 5, 12, 0, 9, 6, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨11950734852140032,[5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10310555150237184,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6222682335131904,[12, 0, 9, 2, 7, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5803336320701440,[4, 12, 0, 6, 2, 7, 10, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done))))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,4674,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,61310060517579817),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨26085741116311808,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17088009810224640,[9, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨16105356761485056,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9366327708475136,[9, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3412158641431296,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,4675,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨26085741116311808,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17088009810224640,[9, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨16105356761485056,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9366327708475136,[9, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3412158641431296,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR05RRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR05RRL : native3View.lookup (625,4675,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4675,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR05RRR : native3View.lookup (625,4675,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4675,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,4675,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨26085741116311808,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17088009810224640,[9, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨16105356761485056,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9366327708475136,[9, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3412158641431296,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,0) .done .done) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨26085741116311808,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17088009810224640,[9, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨16105356761485056,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9366327708475136,[9, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3412158641431296,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR06RRL : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨26085741116311808,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17088009810224640,[9, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨16105356761485056,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9366327708475136,[9, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3412158641431296,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,4675,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR07RRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR07RRL : native3View.lookup (625,4676,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,4676,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR08LRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR08RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(56593902016227524,58951981266903670),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR08RRL : native3View.lookup (625,4676,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,4676,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,4676,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(58951981266903670,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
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

theorem source_R10 : hybridView.lookup (625,4676,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR11RLL : native3View.lookup (625,4676,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR11RRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR11RRL : native3View.lookup (625,4676,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,4676,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR12RLL : native3View.lookup (625,4676,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR12RRL : native3View.lookup (625,4676,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,4676,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR13RLR : native3View.lookup (625,4676,6,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,6,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR13RRL : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨17112168400278784,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨54945425637649152,[11, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

theorem exactR13RRR : native3View.lookup (625,4676,7,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4676,7,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,4676,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

theorem exactR14LLR : native3View.lookup (625,4679,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4679,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR14RLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

theorem exactR14RLR : native3View.lookup (625,4679,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4679,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR14RRL : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done)

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,4679,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

theorem exactR15LRR : native3View.lookup (625,4679,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4679,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,4679,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B084
