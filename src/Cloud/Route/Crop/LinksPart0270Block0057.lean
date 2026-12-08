import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0057
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0057
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,17846,15,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(3098433309074478,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14381803696956227),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,18,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2376442878124234,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16119373137701087),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,22,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(954322849102973,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,24,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1979228993869858,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298446188984887),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,26,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,0,0),[(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8068419949247941),(-21757574346970227,-16318180760227671),(3814797483082240,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,1,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,2,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8396924755859331),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,3,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8267579212833429),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,4,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,6023331755579296),(-21757574346970227,-16318180760227671),(1203405775565759,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,5,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,6481045195787917),(-21757574346970227,-16318180760227671),(448842429806610,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,6,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,5830284417120105),(-16318180760227671,-10878787173485114),(740347103031406,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,7,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1946593388954140,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14358598269372253),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L17846S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L17846S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L17846S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S21O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S21O0.localLedger at h
  simp at h
theorem linksP270L17846S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S22O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L17846S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S23O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S23O0.localLedger at h
  simp at h
theorem linksP270L17846S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S24O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L17846S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S25O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S25O0.localLedger at h
  simp at h
theorem linksP270L17846S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S26O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L17854S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L17854S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L17854S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L17854S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L17854S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L17854S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L17854S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L17854S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0057
