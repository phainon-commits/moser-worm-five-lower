import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0380Block0003
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((380,355,0,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4380968410957048,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,355,1,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(2699240002711880,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,355,2,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(2165242069999067,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,355,3,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,355,4,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4192578154800528,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,355,5,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4600588428369606,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,355,6,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(3988346036594769,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,355,7,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3136850815335799,4305441243766194),(5439393586742556,9151875771474404),(8610882487532388,11448697169914549),(0,5439393586742556),(-3290182890265048,0)]),((380,355,8,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,14613865178555374),(0,5439393586742556),(-4305441243766195,0)]),((380,355,9,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,13103975397116215),(0,5439393586742556),(-4305441243766195,0)]),((380,415,0,0),[(0,589519812669036),(116724922908469264,120262041784483484),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(4949293140317649,6458161865649291),(0,2719696793371278),(-269090077735388,0)]),((380,429,0,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(884279719003555,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(4439301915634512,6458161865649291),(0,1359848396685639),(-538180155470775,0)]),((380,429,1,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4871224501785077,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]),((380,539,1,0),[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(2652839157010665,3537118876014220),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,6799241983428195),(4746450292524941,6458161865649291),(2719696793371278,4079545190056917),(-538180155470775,0)]),((380,1193,0,0),[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6143721980818164),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,4759469388399736),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0380.rows batchQueries = true := by native_decide
theorem linksP380L355S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP380L355S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP380L355S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP380L355S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP380L355S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP380L355S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP380L355S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S6O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP380L355S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S7O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP380L355S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S8O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP380L355S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L355S9O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L355S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP380L415S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L415S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L415S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP380L429S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L429S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L429S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP380L429S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L429S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L429S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP380L539S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L539S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L539S0O0.localLedger at h
  simp at h
theorem linksP380L539S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L539S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L539S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP380L1193S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1193S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1193S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0003
