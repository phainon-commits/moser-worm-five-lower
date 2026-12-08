import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0006
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,1120,0,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-5154044793776422,-4079545190056918),(10763603109415485,11032693187150872),(0,1239325765617727),(11839963420357033,12785277629053386),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((302,1120,1,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-5154044793776422,-4079545190056918),(10763603109415485,11032693187150872),(0,1239325765617727),(11839963420357033,12785277629053386),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((302,1151,0,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5205819616244554,-4079545190056918),(10763603109415485,11301783264886259),(0,679924198342819),(11839963420357033,12378143575827807),(-2366916143616481,0),(2152720621883097,4305441243766194)]),((302,1151,1,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5205903923629578,-4079545190056918),(10763603109415485,11313267083648085),(0,1289598187250168),(11839963420357033,12805803955291030),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((302,1151,2,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5205819616244554,-4079545190056918),(10763603109415485,11313226010819483),(0,1289565040756911),(11839963420357033,12805778735133117),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((302,1152,0,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4965067988804433,-4079545190056918),(10763603109415485,11212446259798037),(0,679924198342819),(11839963420357033,12378143575827807),(-2009730973426114,0),(2152720621883097,4305441243766194)]),((302,1152,1,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4965067988804433,-4079545190056918),(10763603109415485,11212446259798037),(0,1039793964271062),(11839963420357033,12622379187939664),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((302,1161,0,0),[(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(10763603109415485,11653134652263316),(0,1359848396685639),(11839963420357033,12109053498092420),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((302,1161,1,0),[(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(10763603109415485,11653134652263316),(0,1359848396685639),(11839963420357033,12109053498092420),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((302,1200,3,0),[(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(0,1359848396685639),(10763603109415485,11839963420357033),(-2719696793371279,0),(2641195448986508,4305441243766194)]),((302,1228,0,0),[(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2165720532423479,4305441243766194)]),((302,1228,1,0),[(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2170493627452552,4305441243766194)]),((302,1240,0,0),[(0,2358079250676146),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(10898148148283178,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2382254323083393,3229080932824645)]),((302,1240,1,0),[(0,2358079250676146),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(10763603109415485,10898148148283178),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2171414523504356,3229080932824645)]),((302,1245,3,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2633259746155111,4305441243766194)]),((302,1253,0,0),[(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,0),(10898148148283178,11032693187150872),(1359848396685639,2684236170481304),(10763603109415485,11301783264886259),(-1359848396685640,0),(2296774561004020,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L1120S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1120S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1120S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L1120S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1120S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1120S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L1151S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1151S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1151S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L1151S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1151S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1151S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L1151S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1151S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1151S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP302L1152S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1152S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1152S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP302L1152S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1152S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1152S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP302L1161S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1161S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1161S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP302L1161S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1161S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1161S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP302L1200S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1200S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1200S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP302L1228S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1228S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1228S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP302L1228S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1228S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1228S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP302L1240S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1240S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1240S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP302L1240S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1240S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1240S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP302L1245S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1245S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1245S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP302L1253S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1253S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1253S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0006
