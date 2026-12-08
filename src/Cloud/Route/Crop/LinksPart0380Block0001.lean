import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0380Block0001
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((380,173,5,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(864972873647823,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,173,6,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(864748774530365,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,174,1,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(1796031207939711,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,174,2,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(1319823465645316,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,195,0,0),[(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,7253786510795013),(0,5439393586742556),(-3885075254547433,0)]),((380,195,1,0),[(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,7313885426526407),(0,5439393586742556),(-3903744656586719,0)]),((380,195,6,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(5003409114016073,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,196,0,0),[(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(0,7074237752028440),(15638256561884849,16318180760227669),(3767261088295419,4305441243766194),(5839397541038081,10878787173485113),(4305441243766194,6699312692160383),(0,5439393586742556),(-3845081128128561,0)]),((380,196,1,0),[(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,6974734830971853),(0,5439393586742556),(-3866340280097571,0)]),((380,196,2,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8564568910116391),(0,5439393586742556),(-4305441243766195,0)]),((380,196,3,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8564813905936120),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,196,5,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(5182962947415722,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,196,7,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(5182734524842622,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,202,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(0,5439393586742556),(-3375332628563727,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0380.rows batchQueries = true := by native_decide
theorem linksP380L173S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L173S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L173S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP380L173S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L173S6O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L173S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP380L173S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L173S7O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L173S7O0.localLedger at h
  simp at h
theorem linksP380L174S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L174S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L174S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP380L174S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L174S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L174S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP380L174S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L174S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L174S5O0.localLedger at h
  simp at h
theorem linksP380L195S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L195S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L195S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP380L195S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L195S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L195S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP380L195S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L195S6O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L195S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP380L196S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L196S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L196S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP380L196S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L196S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L196S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP380L196S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L196S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L196S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP380L196S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L196S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L196S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP380L196S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L196S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L196S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP380L196S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L196S7O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L196S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP380L202S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L202S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L202S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0001
