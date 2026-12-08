import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0386Block0003
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((386,1236,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6826621887578772),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1236,1,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5108384778738349,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5849158462726458),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((386,1317,4,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-14896632868503070,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((386,1317,5,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-871951651630396),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((386,1317,6,0),[(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1814780593908380),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((386,1317,7,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-2382531744820439),(-10878787173485114,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0386.rows batchQueries = true := by native_decide
theorem linksP386L1231S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S11O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S11O0.localLedger at h
  simp at h
theorem linksP386L1231S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S12O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S12O0.localLedger at h
  simp at h
theorem linksP386L1231S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S13O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S13O0.localLedger at h
  simp at h
theorem linksP386L1231S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S14O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S14O0.localLedger at h
  simp at h
theorem linksP386L1231S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S15O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S15O0.localLedger at h
  simp at h
theorem linksP386L1231S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S16O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S16O0.localLedger at h
  simp at h
theorem linksP386L1231S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S17O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S17O0.localLedger at h
  simp at h
theorem linksP386L1231S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1231S18O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1231S18O0.localLedger at h
  simp at h
theorem linksP386L1236S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1236S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1236S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP386L1236S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1236S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1236S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP386L1239S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1239S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1239S0O0.localLedger at h
  simp at h
theorem linksP386L1239S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1239S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1239S1O0.localLedger at h
  simp at h
theorem linksP386L1317S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1317S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1317S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP386L1317S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1317S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1317S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP386L1317S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1317S6O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1317S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP386L1317S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1317S7O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1317S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0003
