import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0384Block0001
import Cloud.Route.Crop.Target0384
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0384Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((384,988,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-16318180760227671,-13598483966856393),(-10968661007648919,-8610882487532389),(-5439393586742557,-2719696793371279),(-1714420218084236,0)]),((384,988,2,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-11955355010297492,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((384,988,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10982501830311725,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((384,988,7,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10282019870605862,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((384,1001,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-10521585430048119,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((384,1001,1,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-11566014859343640,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((384,1227,0,0),[(60131020892241743,61310060517579817),(141484755040568805,148558992792597245),(225491328345906533,226375608064910089),(-10878787173485114,-8159090380113836),(-8318120409291632,-4603980179320971),(-10878787173485114,-5439393586742557),(-12593121643032444,-8610882487532389),(-2719696793371279,-1359848396685640),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0384.rows batchQueries = true := by native_decide
theorem linksP384L988S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S1O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP384L988S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S2O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP384L988S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S3O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP384L988S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S4O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S4O0.localLedger at h
  simp at h
theorem linksP384L988S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S5O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S5O0.localLedger at h
  simp at h
theorem linksP384L988S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S6O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S6O0.localLedger at h
  simp at h
theorem linksP384L988S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S7O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP384L988S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S8O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S8O0.localLedger at h
  simp at h
theorem linksP384L1001S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L1001S0O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L1001S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP384L1001S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L1001S1O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L1001S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP384L1227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L1227S0O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L1227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0384Block0001
