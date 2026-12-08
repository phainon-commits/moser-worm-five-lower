import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0005
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,6215,2,0),[(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4646777346147918,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((366,6362,0,0),[(7074237752028440,8253277377366513),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12695122770272833),(-4419507289228328,-4079545190056918),(1076360310941548,2152720621883097)]),((366,6362,1,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4714657040883527,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((366,6735,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,19037877553598947),(10763603109415485,11301783264886259),(8159090380113834,10878787173485113),(8610882487532388,11410018815162811),(-5439393586742557,0),(2690900777353871,3229080932824645)]),((366,6735,2,0),[(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(9639928341076752,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]),((366,6822,0,0),[(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(21222713256085320,22991272694092430),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12830141407677340),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]),((366,6894,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8610882487532388,12471363044082795),(0,5439393586742556),(8610882487532388,12757756672162480),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,6894,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8610882487532388,12471363044082795),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,6894,4,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8610882487532388,12471363044082795),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,6946,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8610882487532388,12471363044082795),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,6946,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8610882487532388,12471363044082795),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,6946,3,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8610882487532388,12471363044082795),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,6946,4,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8610882487532388,11785626950420854),(10878787173485113,16318180760227669),(9196276940344634,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,6955,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10531321131578583),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,6996342021120065)]),((366,6955,1,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,11791055048979731),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,6996342021120065)]),((366,6955,2,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,11891606377428077),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L6215S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6215S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6215S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L6362S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6362S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6362S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L6362S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6362S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6362S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L6735S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6735S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6735S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L6735S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6735S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6735S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L6822S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6822S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6822S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L6894S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6894S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6894S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L6894S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6894S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6894S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L6894S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6894S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6894S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L6946S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6946S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6946S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L6946S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6946S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6946S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L6946S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6946S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6946S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L6946S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6946S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6946S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L6955S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6955S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6955S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L6955S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6955S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6955S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L6955S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6955S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6955S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0005
