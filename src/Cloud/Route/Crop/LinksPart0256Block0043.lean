import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0043
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0043
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,13081,17,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12810679372103637,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-4305441243766195,-1821953927394856)]),((256,13081,18,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-4305441243766195,-1756813141808628)]),((256,13081,19,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-4305441243766195,-1756813141808628)]),((256,13082,0,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-21134255982415820,-19037877553598949),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13185413809033971,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,13082,1,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11282425712823911,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,13082,3,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12298068853877221,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,13082,5,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12610419068481248,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,13082,6,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-7852977831137701,-4305441243766195)]),((256,13082,9,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12542208629389005,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,13082,10,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12100482607569580,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,13082,11,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11306494390384460,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,13082,12,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12100468916626713,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,13082,13,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11407498240523364,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,13082,15,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12100468916626713,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,13082,16,0),[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11663113187885688,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,13085,0,0),[(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11530427775376129,-8610882487532389),(-9518938776799475,-8839014578456656),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L13081S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13081S17O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13081S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L13081S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13081S18O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13081S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L13081S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13081S19O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13081S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L13082S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L13082S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L13082S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L13082S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L13082S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L13082S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L13082S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L13082S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L13082S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L13082S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S13O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L13082S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S15O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L13082S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13082S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13082S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP256L13085S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13085S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13085S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0043
