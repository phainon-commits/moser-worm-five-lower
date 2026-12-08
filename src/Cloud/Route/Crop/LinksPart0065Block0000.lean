import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0065Block0000
import Cloud.Route.Crop.Target0065
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0065Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((65,313,1,0),[(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]),((65,313,3,0),[(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]),((65,367,0,0),[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8020577309686458,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]),((65,419,3,0),[(57772941641565597,58951981266903670),(77816615272312842,84890853024341283),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-8446148018922580,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((65,425,0,0),[(58951981266903670,60131020892241743),(81353734148327062,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-4036351166030808),(-5439393586742557,-2719696793371279),(-8227266591848910,-6458161865649292),(-339962099171410,0),(-2152720621883098,0)]),((65,425,2,0),[(58951981266903670,60131020892241743),(81353734148327062,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8468637194021817,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((65,427,0,0),[(60131020892241743,60720540704910780),(81353734148327062,84890853024341283),(0,7074237752028440),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(-4470940964024686,-2719696793371279),(-7511410423879115,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((65,427,1,0),[(60720540704910780,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(-4760010090571000,-2719696793371279),(-7688502049290489,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((65,427,3,0),[(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-5538791273110355),(-2719696793371279,0),(-2152720621883098,0)]),((65,427,5,0),[(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-5451213914468538),(-2719696793371279,0),(-2152720621883098,0)]),((65,439,0,0),[(57772941641565597,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-7686235117382055,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((65,439,2,0),[(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-990927386298300),(-5439393586742557,0),(-4305441243766195,0)]),((65,444,0,0),[(61310060517579817,63668139768255964),(70742377520284402,84890853024341283),(0,28296951008113761),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9962770861948643,0),(-8610882487532389,-4662395829655639),(-10878787173485114,0),(-8149172012582485,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0065.rows batchQueries = true := by native_decide
theorem linksP65L313S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L313S1O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L313S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP65L313S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L313S2O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L313S2O0.localLedger at h
  simp at h
theorem linksP65L313S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L313S3O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L313S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP65L313S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L313S4O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L313S4O0.localLedger at h
  simp at h
theorem linksP65L367S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L367S0O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L367S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP65L419S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L419S3O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L419S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP65L425S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L425S0O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L425S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP65L425S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L425S2O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L425S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP65L427S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L427S0O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L427S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP65L427S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L427S1O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L427S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP65L427S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L427S2O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L427S2O0.localLedger at h
  simp at h
theorem linksP65L427S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L427S3O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L427S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP65L427S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L427S5O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L427S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP65L439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L439S0O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP65L439S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L439S2O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L439S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP65L444S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L444S0O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L444S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0065Block0000
