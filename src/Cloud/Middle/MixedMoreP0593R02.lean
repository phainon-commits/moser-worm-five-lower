import Dec03.DirectRoute
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.MixedMoreP0593R02
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxWholeL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def boxWholeLL : Box := [(62489100142917890,63078619955586927),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def boxWholeLLL : Box := [(62489100142917890,63078619955586927),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def boxWholeLLLL : Box := [(62489100142917890,63078619955586927),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def ruleWholeLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryWholeLLLL : EfficientHigh.check ruleWholeLLLL boxWholeLLLL = true := by decide +kernel

theorem areaWholeLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLL boxWholeLLLL).symm.trans geometryWholeLLLL) hit

def boxWholeLLLR : Box := [(62489100142917890,63078619955586927),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def boxWholeLLLRL : Box := [(62489100142917890,62783860049252408),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def boxWholeLLLRLL : Box := [(62489100142917890,62783860049252408),(336026293221350912,336468433080852689),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def boxWholeLLLRLLL : Box := [(62489100142917890,62783860049252408),(336026293221350912,336468433080852689),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,84990524792852),(-1614540466412324,-1076360310941549)]

def boxWholeLLLRLLLL : Box := [(62489100142917890,62783860049252408),(336026293221350912,336468433080852689),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-1019886297514230),(-5381801554707744,-5314529035273898),(0,84990524792852),(-1614540466412324,-1076360310941549)]

def ruleWholeLLLRLLLL : FullHigh.Rule := .corner [⟨⟨16345147869510144,[8, 5, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22668474594270976,[8, 5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26848880056220416,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6195091517926400,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLLRLLLL : EfficientHigh.check ruleWholeLLLRLLLL boxWholeLLLRLLLL = true := by decide +kernel

theorem areaWholeLLLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLLLL boxWholeLLLRLLLL).symm.trans geometryWholeLLLRLLLL) hit

def boxWholeLLLRLLLR : Box := [(62489100142917890,62783860049252408),(336026293221350912,336468433080852689),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1019886297514230,-679924198342820),(-5381801554707744,-5314529035273898),(0,84990524792852),(-1614540466412324,-1076360310941549)]

def ruleWholeLLLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryWholeLLLRLLLR : EfficientHigh.check ruleWholeLLLRLLLR boxWholeLLLRLLLR = true := by decide +kernel

theorem areaWholeLLLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLLLR boxWholeLLLRLLLR).symm.trans geometryWholeLLLRLLLR) hit

theorem areaWholeLLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLRLLL 5 hit with left | right
  · exact areaWholeLLLRLLLL p w left
  · exact areaWholeLLLRLLLR p w right

def boxWholeLLLRLLR : Box := [(62489100142917890,62783860049252408),(336026293221350912,336468433080852689),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(84990524792852,169981049585704),(-1614540466412324,-1076360310941549)]

def ruleWholeLLLRLLR : FullHigh.Rule := .corner [⟨⟨16345147869510144,[8, 5, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22668474594270976,[8, 5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26848880056220416,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6195091517926400,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLLRLLR : EfficientHigh.check ruleWholeLLLRLLR boxWholeLLLRLLR = true := by decide +kernel

theorem areaWholeLLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLLR boxWholeLLLRLLR).symm.trans geometryWholeLLLRLLR) hit

theorem areaWholeLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLRLL 7 hit with left | right
  · exact areaWholeLLLRLLL p w left
  · exact areaWholeLLLRLLR p w right

def boxWholeLLLRLR : Box := [(62489100142917890,62783860049252408),(336468433080852689,336910572940354467),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def ruleWholeLLLRLR : FullHigh.Rule := .corner [⟨⟨12413149763042304,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨33845391441413888,[8, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨19672984035965952,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨6126068797505792,[8, 5, 12, 0, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryWholeLLLRLR : EfficientHigh.check ruleWholeLLLRLR boxWholeLLLRLR = true := by decide +kernel

theorem areaWholeLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLR boxWholeLLLRLR).symm.trans geometryWholeLLLRLR) hit

theorem areaWholeLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLRL 1 hit with left | right
  · exact areaWholeLLLRLL p w left
  · exact areaWholeLLLRLR p w right

def boxWholeLLLRR : Box := [(62783860049252408,63078619955586927),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def ruleWholeLLLRR : FullHigh.Rule := .corner [⟨⟨16345147869510144,[8, 5, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22668474594270976,[8, 5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26848880056220416,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6195091517926400,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryWholeLLLRR : EfficientHigh.check ruleWholeLLLRR boxWholeLLLRR = true := by decide +kernel

theorem areaWholeLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRR boxWholeLLLRR).symm.trans geometryWholeLLLRR) hit

theorem areaWholeLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLR 0 hit with left | right
  · exact areaWholeLLLRL p w left
  · exact areaWholeLLLRR p w right

theorem areaWholeLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLL 2 hit with left | right
  · exact areaWholeLLLL p w left
  · exact areaWholeLLLR p w right

def boxWholeLLR : Box := [(62489100142917890,63078619955586927),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(169981049585704,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleWholeLLR : FullHigh.Rule := .corner [⟨⟨16345147869510144,[8, 5, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22668474594270976,[8, 5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26848880056220416,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6195091517926400,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLR : EfficientHigh.check ruleWholeLLR boxWholeLLR = true := by decide +kernel

theorem areaWholeLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLR boxWholeLLR).symm.trans geometryWholeLLR) hit

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLL 7 hit with left | right
  · exact areaWholeLLL p w left
  · exact areaWholeLLR p w right

def boxWholeLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleWholeLR : FullHigh.Rule := .corner [⟨⟨16345147869510144,[8, 5, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22668474594270976,[8, 5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26848880056220416,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6195091517926400,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryWholeLR : EfficientHigh.check ruleWholeLR boxWholeLR = true := by decide +kernel

theorem areaWholeLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLR boxWholeLR).symm.trans geometryWholeLR) hit

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeL 0 hit with left | right
  · exact areaWholeLL p w left
  · exact areaWholeLR p w right

def boxWholeR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4910893918670817,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5314529035273898),(339962099171409,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨16345147869510144,[8, 5, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22668474594270976,[8, 5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26848880056220416,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6195091517926400,[8, 5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 7 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : tailAdaptiveView.lookup (593,1536,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.MixedMoreP0593R02
