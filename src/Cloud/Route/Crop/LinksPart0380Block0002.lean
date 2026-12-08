import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0380Block0002
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((380,202,2,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,202,3,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(10878787173485113,15508988390700547),(5530406651468101,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,203,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(15638256561884849,16318180760227669),(3767261088295419,4305441243766194),(10878787173485113,14456060488764192),(4305441243766194,7622569350745784),(0,5439393586742556),(-3845081128128561,0)]),((380,203,1,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(0,5439393586742556),(-3664798792453189,0)]),((380,203,2,0),[(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,14881665785645452),(2345371643575080,4305441243766194),(5439393586742556,10023853363838654),(-4305441243766195,0)]),((380,203,3,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(2505958477072065,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,203,6,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(5141241600467762,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,203,8,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(5140903650351724,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,217,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,17678029156913308),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,7220193260454531),(0,5439393586742556),(-4305441243766195,0)]),((380,217,1,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8344903496419589),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,217,3,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4928602522765598,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,224,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,17678029156913308),(3767261088295419,4305441243766194),(10878787173485113,15742687741412176),(4305441243766194,8019424388181851),(0,5439393586742556),(-4305441243766195,0)]),((380,224,1,0),[(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(1360757943666382,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,224,2,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(2159913410919963,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((380,224,5,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4552252194288964,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,224,7,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4552109520252769,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0380.rows batchQueries = true := by native_decide
theorem linksP380L202S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L202S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L202S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP380L202S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L202S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L202S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP380L203S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L203S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L203S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP380L203S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L203S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L203S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP380L203S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L203S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L203S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP380L203S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L203S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L203S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP380L203S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L203S6O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L203S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP380L203S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L203S8O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L203S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP380L217S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L217S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L217S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP380L217S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L217S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L217S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP380L217S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L217S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L217S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP380L224S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L224S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L224S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP380L224S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L224S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L224S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP380L224S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L224S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L224S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP380L224S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L224S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L224S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP380L224S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L224S7O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L224S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0002
