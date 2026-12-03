import Dec03.DirectRoute
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.MixedMoreP0593R03
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(60720540704910780,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]

def boxWholeL : Box := [(60720540704910780,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨50653234313043456,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨21404359724884480,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(60720540704910780,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]

def boxWholeRL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]

def boxWholeRLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,-339962099171410),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]

def boxWholeRLLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,-339962099171410),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLLLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,-339962099171410),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLLLLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4978166438104664),(-679924198342820,-339962099171410),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLLLLL : FullHigh.Rule := .corner [⟨⟨33884546260267264,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨20513423057353728,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨17659624720306944,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryWholeRLLLLL : EfficientHigh.check ruleWholeRLLLLL boxWholeRLLLLL = true := by decide +kernel

theorem areaWholeRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLLLLL boxWholeRLLLLL).symm.trans geometryWholeRLLLLL) hit

def boxWholeRLLLLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-4978166438104664,-4843621399236970),(-679924198342820,-339962099171410),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLLLLR : FullHigh.Rule := .corner [⟨⟨17981272537730816,[5, 0, 9, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨54076321500197120,[4, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryWholeRLLLLR : EfficientHigh.check ruleWholeRLLLLR boxWholeRLLLLR = true := by decide +kernel

theorem areaWholeRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLLLLR boxWholeRLLLLR).symm.trans geometryWholeRLLLLR) hit

theorem areaWholeRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLLLL 4 hit with left | right
  · exact areaWholeRLLLLL p w left
  · exact areaWholeRLLLLR p w right

def boxWholeRLLLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,-339962099171410),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLLLR : FullHigh.Rule := .corner [⟨⟨33884546260267264,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨20513423057353728,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨17659624720306944,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryWholeRLLLR : EfficientHigh.check ruleWholeRLLLR boxWholeRLLLR = true := by decide +kernel

theorem areaWholeRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLLLR boxWholeRLLLR).symm.trans geometryWholeRLLLR) hit

theorem areaWholeRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLLL 6 hit with left | right
  · exact areaWholeRLLLL p w left
  · exact areaWholeRLLLR p w right

def boxWholeRLLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,-339962099171410),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleWholeRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryWholeRLLR : EfficientHigh.check ruleWholeRLLR boxWholeRLLR = true := by decide +kernel

theorem areaWholeRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLLR boxWholeRLLR).symm.trans geometryWholeRLLR) hit

theorem areaWholeRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLL 8 hit with left | right
  · exact areaWholeRLLL p w left
  · exact areaWholeRLLR p w right

def boxWholeRLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]

def boxWholeRLRL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4978166438104664),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLLL : FullHigh.Rule := .corner [⟨⟨33884546260267264,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨20513423057353728,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨17659624720306944,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryWholeRLRLLL : EfficientHigh.check ruleWholeRLRLLL boxWholeRLRLLL = true := by decide +kernel

theorem areaWholeRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLL boxWholeRLRLLL).symm.trans geometryWholeRLRLLL) hit

def boxWholeRLRLLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-4978166438104664,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLRL : Box := [(60720540704910780,61015300611245298),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-4978166438104664,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLLRL : FullHigh.Rule := .corner [⟨⟨33884546260267264,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨20513423057353728,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨17659624720306944,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryWholeRLRLLRL : EfficientHigh.check ruleWholeRLRLLRL boxWholeRLRLLRL = true := by decide +kernel

theorem areaWholeRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRL boxWholeRLRLLRL).symm.trans geometryWholeRLRLLRL) hit

def boxWholeRLRLLRR : Box := [(61015300611245298,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-4978166438104664,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLRRL : Box := [(61015300611245298,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(5269412537156851,5439393586742556),(-4978166438104664,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLRRLL : Box := [(61015300611245298,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLRRLLL : Box := [(61015300611245298,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-339962099171410,-169981049585705),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryWholeRLRLLRRLLL : EfficientHigh.check ruleWholeRLRLLRRLLL boxWholeRLRLLRRLLL = true := by decide +kernel

theorem areaWholeRLRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRLLL boxWholeRLRLLRRLLL).symm.trans geometryWholeRLRLLRRLLL) hit

def boxWholeRLRLLRRLLR : Box := [(61015300611245298,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLRRLLRL : Box := [(61015300611245298,61310060517579817),(336026293221350912,336468433080852689),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLRRLLRLL : Box := [(61015300611245298,61310060517579817),(336026293221350912,336468433080852689),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxWholeRLRLLRRLLRLLL : Box := [(61015300611245298,61310060517579817),(336026293221350912,336468433080852689),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1614540466412324)]

def ruleWholeRLRLLRRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryWholeRLRLLRRLLRLLL : EfficientHigh.check ruleWholeRLRLLRRLLRLLL boxWholeRLRLLRRLLRLLL = true := by decide +kernel

theorem areaWholeRLRLLRRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRLLRLLL boxWholeRLRLLRRLLRLLL).symm.trans geometryWholeRLRLLRRLLRLLL) hit

def boxWholeRLRLLRRLLRLLR : Box := [(61015300611245298,61310060517579817),(336026293221350912,336468433080852689),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxWholeRLRLLRRLLRLLRL : Box := [(61015300611245298,61310060517579817),(336026293221350912,336468433080852689),(3537118876014220,4421398595017775),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleWholeRLRLLRRLLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryWholeRLRLLRRLLRLLRL : EfficientHigh.check ruleWholeRLRLLRRLLRLLRL boxWholeRLRLLRRLLRLLRL = true := by decide +kernel

theorem areaWholeRLRLLRRLLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRLLRLLRL boxWholeRLRLLRRLLRLLRL).symm.trans geometryWholeRLRLLRRLLRLLRL) hit

def boxWholeRLRLLRRLLRLLRR : Box := [(61015300611245298,61310060517579817),(336026293221350912,336468433080852689),(4421398595017775,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleWholeRLRLLRRLLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryWholeRLRLLRRLLRLLRR : EfficientHigh.check ruleWholeRLRLLRRLLRLLRR boxWholeRLRLLRRLLRLLRR = true := by decide +kernel

theorem areaWholeRLRLLRRLLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRLLRLLRR boxWholeRLRLLRRLLRLLRR).symm.trans geometryWholeRLRLLRRLLRLLRR) hit

theorem areaWholeRLRLLRRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLRRLLRLLR 2 hit with left | right
  · exact areaWholeRLRLLRRLLRLLRL p w left
  · exact areaWholeRLRLLRRLLRLLRR p w right

theorem areaWholeRLRLLRRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLRRLLRLL 8 hit with left | right
  · exact areaWholeRLRLLRRLLRLLL p w left
  · exact areaWholeRLRLLRRLLRLLR p w right

def boxWholeRLRLLRRLLRLR : Box := [(61015300611245298,61310060517579817),(336026293221350912,336468433080852689),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLLRRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryWholeRLRLLRRLLRLR : EfficientHigh.check ruleWholeRLRLLRRLLRLR boxWholeRLRLLRRLLRLR = true := by decide +kernel

theorem areaWholeRLRLLRRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRLLRLR boxWholeRLRLLRRLLRLR).symm.trans geometryWholeRLRLLRRLLRLR) hit

theorem areaWholeRLRLLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLRRLLRL 7 hit with left | right
  · exact areaWholeRLRLLRRLLRLL p w left
  · exact areaWholeRLRLLRRLLRLR p w right

def boxWholeRLRLLRRLLRR : Box := [(61015300611245298,61310060517579817),(336468433080852689,336910572940354467),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4978166438104664,-4843621399236970),(-169981049585705,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryWholeRLRLLRRLLRR : EfficientHigh.check ruleWholeRLRLLRRLLRR boxWholeRLRLLRRLLRR = true := by decide +kernel

theorem areaWholeRLRLLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRLLRR boxWholeRLRLLRRLLRR).symm.trans geometryWholeRLRLLRRLLRR) hit

theorem areaWholeRLRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLRRLLR 1 hit with left | right
  · exact areaWholeRLRLLRRLLRL p w left
  · exact areaWholeRLRLLRRLLRR p w right

theorem areaWholeRLRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLRRLL 5 hit with left | right
  · exact areaWholeRLRLLRRLLL p w left
  · exact areaWholeRLRLLRRLLR p w right

def boxWholeRLRLLRRLR : Box := [(61015300611245298,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(5354403061949703,5439393586742556),(-4978166438104664,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLLRRLR : FullHigh.Rule := .corner [⟨⟨43650183230747136,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨28407410807180800,[5, 0, 6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryWholeRLRLLRRLR : EfficientHigh.check ruleWholeRLRLLRRLR boxWholeRLRLLRRLR = true := by decide +kernel

theorem areaWholeRLRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRLR boxWholeRLRLLRRLR).symm.trans geometryWholeRLRLLRRLR) hit

theorem areaWholeRLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLRRL 3 hit with left | right
  · exact areaWholeRLRLLRRLL p w left
  · exact areaWholeRLRLLRRLR p w right

def boxWholeRLRLLRRR : Box := [(61015300611245298,61310060517579817),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(5269412537156851,5439393586742556),(-4978166438104664,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryWholeRLRLLRRR : EfficientHigh.check ruleWholeRLRLLRRR boxWholeRLRLLRRR = true := by decide +kernel

theorem areaWholeRLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLLRRR boxWholeRLRLLRRR).symm.trans geometryWholeRLRLLRRR) hit

theorem areaWholeRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLRR 2 hit with left | right
  · exact areaWholeRLRLLRRL p w left
  · exact areaWholeRLRLLRRR p w right

theorem areaWholeRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLLR 0 hit with left | right
  · exact areaWholeRLRLLRL p w left
  · exact areaWholeRLRLLRR p w right

theorem areaWholeRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLL 4 hit with left | right
  · exact areaWholeRLRLLL p w left
  · exact areaWholeRLRLLR p w right

def boxWholeRLRLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-339962099171410,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleWholeRLRLR : FullHigh.Rule := .corner [⟨⟨33884546260267264,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨20513423057353728,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨17659624720306944,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryWholeRLRLR : EfficientHigh.check ruleWholeRLRLR boxWholeRLRLR = true := by decide +kernel

theorem areaWholeRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLR boxWholeRLRLR).symm.trans geometryWholeRLRLR) hit

theorem areaWholeRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRL 6 hit with left | right
  · exact areaWholeRLRLL p w left
  · exact areaWholeRLRLR p w right

def boxWholeRLRR : Box := [(60720540704910780,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-339962099171410,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleWholeRLRR : FullHigh.Rule := .corner [⟨⟨23269494797230848,[2, 1, 11, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨16693034274459648,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨32095064966237440,[2, 1, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryWholeRLRR : EfficientHigh.check ruleWholeRLRR boxWholeRLRR = true := by decide +kernel

theorem areaWholeRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRR boxWholeRLRR).symm.trans geometryWholeRLRR) hit

theorem areaWholeRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLR 8 hit with left | right
  · exact areaWholeRLRL p w left
  · exact areaWholeRLRR p w right

theorem areaWholeRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRL 5 hit with left | right
  · exact areaWholeRLL p w left
  · exact areaWholeRLR p w right

def boxWholeRR : Box := [(60720540704910780,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]

def ruleWholeRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryWholeRR : EfficientHigh.check ruleWholeRR boxWholeRR = true := by decide +kernel

theorem areaWholeRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRR boxWholeRR).symm.trans geometryWholeRR) hit

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeR 1 hit with left | right
  · exact areaWholeRL p w left
  · exact areaWholeRR p w right

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 5 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : tailAdaptiveView.lookup (593,1585,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.MixedMoreP0593R03
