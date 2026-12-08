import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0044
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,13085,1,0),[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12686574577892113,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((256,13085,2,0),[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12686574577892113,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((256,13085,9,0),[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]),((256,13085,10,0),[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12259126768331304,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]),((256,13085,11,0),[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12092216880957490,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]),((256,13097,0,0),[(69563337894946331,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10645554035406910,-10494513031680099),(-10878787173485114,-10198862975142295),(-13534599505422216,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L13085S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L13085S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L13085S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S7O0.localLedger at h
  simp at h
theorem linksP256L13085S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S8O0.localLedger at h
  simp at h
theorem linksP256L13085S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L13085S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L13085S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L13097S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13097S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13097S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L13097S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13097S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13097S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0044
