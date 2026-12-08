import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0007
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,3831,1,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8072702332061613),(12238635570170752,13598483966856391),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4254255852417293)]),((382,3831,2,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(13598483966856391,14958332363542030),(7534522176590839,8072702332061613),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(598629991685132,2152720621883097)]),((382,3831,4,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(7534522176590839,8072702332061613),(12238635570170752,13598483966856391),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(90529558269550,2152720621883097)]),((382,3836,7,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(12726812258978,2152720621883097)]),((382,3836,17,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16246271604833461),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(746511630201350,2152720621883097)]),((382,3836,28,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(147032800058451,2152720621883097)]),((382,3836,34,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(99012178239695,2152720621883097)]),((382,4358,1,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12651109991834466),(0,2719696793371278),(60276897988667,2152720621883097)]),((382,4358,2,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12253477452958730),(0,2719696793371278),(60276897988667,2152720621883097)]),((382,4358,3,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12093581651788568),(0,2719696793371278),(60276897988667,2152720621883097)]),((382,4358,4,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12738931625720072),(0,2719696793371278),(60276897988667,2152720621883097)]),((382,4358,6,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12582124933606316),(0,2719696793371278),(60276897988667,2152720621883097)]),((382,4358,7,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12327386206587492),(5439393586742556,8159090380113834),(8610882487532388,12500789924336004),(0,2719696793371278),(143434243812197,2152720621883097)]),((382,4358,8,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12431187332526949),(5439393586742556,8159090380113834),(8610882487532388,12653151383473561),(0,2719696793371278),(167758005255640,2152720621883097)]),((382,4412,1,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8898072352026192,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L3831S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3831S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3831S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L3831S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3831S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3831S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L3831S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3831S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3831S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L3836S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3836S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3836S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L3836S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3836S17O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3836S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L3836S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3836S28O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3836S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L3836S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3836S34O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3836S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L4358S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L4358S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L4358S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L4358S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L4358S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S5O0.localLedger at h
  simp at h
theorem linksP382L4358S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L4358S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L4358S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4358S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4358S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L4412S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4412S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4412S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0007
