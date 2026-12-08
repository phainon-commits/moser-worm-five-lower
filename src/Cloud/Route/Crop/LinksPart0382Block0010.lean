import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0010
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,4678,2,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10717118755501619),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]),((382,4695,9,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12861160760758788),(0,2719696793371278),(0,4305441243766194)]),((382,4695,11,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12633756361462312),(2719696793371278,5439393586742556),(0,4305441243766194)]),((382,4695,33,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,11608912906802240),(0,2719696793371278),(0,4305441243766194)]),((382,4695,34,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,11506862780397905),(2719696793371278,5439393586742556),(115622174241378,4305441243766194)]),((382,4695,40,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20561790103125859),(10763603109415485,11421015524588939),(4118941778877229,5439393586742556),(9042016043028238,10118646569947429),(0,2719696793371278),(866870870674782,4305441243766194)]),((382,4695,42,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20561803794068726),(10763603109415485,11421021289196462),(4118933852541884,5439393586742556),(9042018204756059,10118650893403072),(2719696793371278,5439393586742556),(847444143322157,4305441243766194)]),((382,5022,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(824156570080979,4305441243766194)]),((382,5022,1,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,2719696793371278),(810706299577860,4305441243766194)]),((382,5022,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(548961412690729,4305441243766194)]),((382,5022,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(1480921187484031,4305441243766194)]),((382,5022,4,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(428779433898630,4305441243766194)]),((382,5027,1,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12908704361305013),(0,2719696793371278),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]),((382,5027,7,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8540709920154492,10878787173485113),(10763603109415485,11816372484644957),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]),((382,5027,8,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8540721449369538,10878787173485113),(10763603109415485,11816367440613375),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5351391808871857),(0,4305441243766194)]),((382,5043,1,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13936822833614109),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L4678S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4678S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4678S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L4695S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4695S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4695S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L4695S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4695S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4695S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L4695S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4695S33O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4695S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L4695S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4695S34O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4695S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L4695S40O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4695S40O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4695S40O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L4695S42O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4695S42O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4695S42O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L5022S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5022S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5022S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L5022S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5022S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5022S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L5022S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5022S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5022S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L5022S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5022S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5022S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L5022S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5022S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5022S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L5027S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5027S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5027S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L5027S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5027S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5027S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L5027S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5027S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5027S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L5043S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5043S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5043S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0010
