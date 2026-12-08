import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0386Block0002
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((386,1140,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6989362522561551),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1140,1,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5233343455439221,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5954219155409698),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-10507790003669557,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-10921946069434131,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,2,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-11336717507051788,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-10612914827611490,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,4,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-11815404030581088,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,5,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-11843799766663614,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,6,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-10801418214190650,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,7,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-10839360140331321,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1231,8,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10333316230649582,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0386.rows batchQueries = true := by native_decide
theorem linksP386L992S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L992S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L992S3O0.localLedger at h
  simp at h
theorem linksP386L992S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L992S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L992S4O0.localLedger at h
  simp at h
theorem linksP386L992S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L992S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L992S5O0.localLedger at h
  simp at h
theorem linksP386L1140S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1140S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1140S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP386L1140S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1140S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1140S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP386L1231S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP386L1231S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP386L1231S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP386L1231S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP386L1231S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP386L1231S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP386L1231S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S6O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP386L1231S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S7O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP386L1231S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S8O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP386L1231S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S9O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S9O0.localLedger at h
  simp at h
theorem linksP386L1231S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S10O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S10O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0002
