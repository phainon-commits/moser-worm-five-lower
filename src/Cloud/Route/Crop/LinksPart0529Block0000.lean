import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0529Block0000
import Cloud.Route.Crop.Target0529
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0529Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((529,198,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-3835343264870276,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2499200915903189),(-11785487158688421,-9318908156758081),(0,2719696793371278),(-4305441243766195,-570717762058600)]),((529,198,1,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-3835343264870276,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2499200915903189),(-11785487158688421,-9318908156758081),(0,2719696793371278),(-4305441243766195,0)]),((529,226,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4492236144790714),(0,2719696793371278),(-4305441243766195,0)]),((529,262,5,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-183192021322624),(0,2719696793371278),(-4305441243766195,0)]),((529,273,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-2016363874957304),(0,2719696793371278),(-2755757656019590,0)]),((529,273,5,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,-745280886495182),(-7308520018074343,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]),((529,631,0,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8233304297653348,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-1076360310941549,0)]),((529,670,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3959942374176899,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]),((529,741,2,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3921361297177112,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2844598184284890),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((529,741,5,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3507050307585357,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3342357632380089),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((529,750,1,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2279441827334137),(0,679924198342819),(-2152720621883098,0)]),((529,788,3,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-5090417217664991,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((529,964,2,0),[(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2814331112485199),(0,1359848396685639),(-1076360310941549,0)]),((529,967,1,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3074112429934797),(0,1359848396685639),(-1076360310941549,0)]),((529,1271,10,0),[(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6458161865649292,-4322111768146868),(0,1359848396685639),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0529.rows batchQueries = true := by native_decide
theorem linksP529L198S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L198S0O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L198S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP529L198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L198S1O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP529L226S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L226S0O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L226S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP529L247S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L247S8O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L247S8O0.localLedger at h
  simp at h
theorem linksP529L262S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L262S5O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L262S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP529L273S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L273S0O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L273S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP529L273S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L273S5O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L273S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP529L631S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L631S0O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L631S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP529L670S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L670S2O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L670S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP529L741S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L741S2O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L741S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP529L741S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L741S5O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L741S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP529L750S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L750S1O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L750S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP529L788S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L788S3O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L788S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP529L964S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L964S2O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L964S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP529L967S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L967S1O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L967S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP529L1271S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L1271S10O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L1271S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0529Block0000
