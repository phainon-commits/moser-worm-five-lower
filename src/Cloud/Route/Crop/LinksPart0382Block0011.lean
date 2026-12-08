import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0011
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,5043,2,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13936822833614109),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,5059,0,0),[(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13185413809033969),(8490526849938658,10878787173485113),(12916323731298582,14515702559349385),(2719696793371278,3399620991714097),(2152720621883097,4305441243766194)]),((382,5093,9,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12159915711132063),(12916323731298582,13587361516928668),(3750804574969037,5439393586742556),(12916323731298582,14133554476856460),(0,2293855507869545),(2152720621883097,4305441243766194)]),((382,5093,10,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13527466524188402),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,5521,0,0),[(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12093521843985516),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,4843621399236968)]),((382,5521,1,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,5521,2,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,5521,3,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,5521,4,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12171315943084804),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,6416,0,0),[(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21077650148627406),(10763603109415485,11747507762598850),(13598483966856391,16226214373533003),(10763603109415485,12914076254940540),(122280295930482,2719696793371278),(4305441243766194,5773518165112966)]),((382,6416,1,0),[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,11739505046204998),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6433080778892510)]),((382,6455,1,0),[(4716158501352293,7074237752028440),(113187804032455044,116724922908469264),(12379916066049770,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12646142341301491),(13598483966856391,16318180760227669),(10851550844090657,12916323731298582),(0,2719696793371278),(5381801554707742,5919981710178516)]),((382,6569,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11708039656616456),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,6996342021120065)]),((382,6569,1,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11708039656616456),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,6996342021120065)]),((382,6569,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10467803083010090),(16318180760227669,19469513710813213),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,6569,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10722675837153824),(16318180760227669,20526450176705898),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L5043S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5043S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5043S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L5059S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5059S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5059S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L5093S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5093S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5093S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L5093S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5093S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5093S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L5521S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5521S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5521S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L5521S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5521S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5521S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L5521S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5521S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5521S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L5521S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5521S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5521S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L5521S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L5521S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L5521S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L6416S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6416S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6416S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L6416S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6416S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6416S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L6455S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6455S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6455S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L6569S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L6569S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L6569S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L6569S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0011
