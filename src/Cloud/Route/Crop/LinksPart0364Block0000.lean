import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0364Block0000
import Cloud.Route.Crop.Target0364
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0364Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((364,189,0,0),[(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4812519179922377,5956339810402235),(-1359848396685640,0),(-1069031333051951,0)]),((364,189,2,0),[(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4805547607699208,5976936032506096),(-1359848396685640,0),(-1102788154130899,0)]),((364,189,4,0),[(5895198126690366,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(-2083579198675885,0)]),((364,190,0,0),[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9008995628042358,9178976677628063),(4036351166030806,4305441243766194),(2849737331891675,5439393586742556),(4658805199744729,5981688951408837),(-1359848396685640,0),(-1058405720235119,0)]),((364,190,1,0),[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8839014578456653,9008995628042358),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4642729150514867,5998253551126276),(-1359848396685640,0),(-1090306337691650,0)]),((364,206,0,0),[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,7909283635118938),(-5439393586742557,0),(-2152720621883098,0)]),((364,206,3,0),[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1847468800867746,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]),((364,206,5,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174495548261802,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]),((364,860,0,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,11877083889925673),(-5439393586742557,-4079545190056918),(-269090077735388,0)]),((364,860,1,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(5469490602620318,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((364,860,3,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(4990492069708834,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((364,863,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(5977220660002545,8610882487532388),(-5439393586742557,-2719696793371279),(-269090077735388,0)]),((364,863,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4341929768235120,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0364.rows batchQueries = true := by native_decide
theorem linksP364L189S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L189S0O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L189S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP364L189S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L189S1O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L189S1O0.localLedger at h
  simp at h
theorem linksP364L189S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L189S2O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L189S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP364L189S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L189S3O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L189S3O0.localLedger at h
  simp at h
theorem linksP364L189S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L189S4O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L189S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP364L190S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L190S0O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L190S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP364L190S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L190S1O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L190S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP364L206S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L206S0O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L206S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP364L206S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L206S3O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L206S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP364L206S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L206S4O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L206S4O0.localLedger at h
  simp at h
theorem linksP364L206S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L206S5O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L206S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP364L860S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L860S0O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L860S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP364L860S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L860S1O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L860S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP364L860S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L860S3O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L860S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP364L863S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L863S0O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L863S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP364L863S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P364L863S1O0.localLedger k = some b → Target0364.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P364L863S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0364Block0000
