import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0070
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0070
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,25354,7,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(3842528127571797,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15253665276594076),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,9,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(5531160373901738,8556635369012816),(-16318180760227671,-10878787173485114),(8610882487532388,14425866915710420),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,10,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,13363130534073622),(-16318180760227671,-10878787173485114),(2784884776681600,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,11,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11967203440485148),(-16318180760227671,-10878787173485114),(4391795064461247,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,13,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14910534219544867),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,14,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,13529521606770363),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,16,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14864291979146968),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,17,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,13314307190657284),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,25,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(3022088288191293,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,26,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(5096664611068079,8610882487532388),(-5439393586742557,0),(8610882487532388,14318132165712433),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,27,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(3182237732092469,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,28,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(3189493211236148,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L25354S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S6O0.localLedger at h
  simp at h
theorem linksP270L25354S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L25354S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S8O0.localLedger at h
  simp at h
theorem linksP270L25354S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L25354S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L25354S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L25354S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S12O0.localLedger at h
  simp at h
theorem linksP270L25354S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L25354S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L25354S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S15O0.localLedger at h
  simp at h
theorem linksP270L25354S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L25354S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L25354S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S25O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L25354S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S26O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L25354S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S27O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L25354S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S28O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0070
