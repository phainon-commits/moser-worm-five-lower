import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0007
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,1253,1,0),[(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,0),(10763603109415485,10898148148283178),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(2192626117461301,3229080932824645)]),((302,1254,0,0),[(2358079250676146,3537118876014219),(121920066257615149,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10830875628849331,10898148148283178),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2777747471992143,3229080932824645)]),((302,1254,1,0),[(2358079250676146,3537118876014219),(121809531292739705,121920066257615149),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10830875628849331,10898148148283178),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2775674375011672,3229080932824645)]),((302,1254,2,0),[(2358079250676146,3537118876014219),(121920066257615149,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,10830875628849331),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2725409879714575,3229080932824645)]),((302,1254,3,0),[(2358079250676146,3537118876014219),(121809531292739705,121920066257615149),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,10830875628849331),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2723317327183714,3229080932824645)]),((302,1254,4,0),[(2358079250676146,3537118876014219),(121698996327864260,121809531292739705),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,10830875628849331),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2721194510463356,3229080932824645)]),((302,1255,0,0),[(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-339962099171410,0),(10898148148283178,11032693187150872),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2671729133884140,3229080932824645)]),((302,1255,1,0),[(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-339962099171410,0),(10763603109415485,10898148148283178),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2567054669904944,3229080932824645)]),((302,1260,1,0),[(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10898148148283178,11032693187150872),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2252162983959199,3229080932824645)]),((302,1261,0,0),[(3537118876014219,4716158501352293),(121809531292739705,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,0),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2325203443579804,3229080932824645)]),((302,1261,1,0),[(3537118876014219,4716158501352293),(121588461362988816,121809531292739705),(5305678314021330,7074237752028440),(-679924198342820,0),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2320751004844200,3229080932824645)]),((302,1270,0,0),[(3537118876014219,3831878782348737),(122030601222490594,122914880941494149),(5305678314021330,7074237752028440),(-679924198342820,0),(10763603109415485,11032693187150872),(1359848396685639,2412960946206717),(11301783264886259,11839963420357033),(-1359848396685640,0),(2643001932869039,3229080932824645)]),((302,1318,0,0),[(0,2358079250676146),(121588461362988816,122030601222490594),(7074237752028440,8842797190035550),(-2719696793371279,-1359848396685640),(10898148148283178,11032693187150872),(1359848396685639,2613302674910368),(11839963420357033,12378143575827807),(-2613534700363170,-1359848396685640),(3229080932824645,4305441243766194)]),((302,1327,0,0),[(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2716070494951320,-1359848396685640),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((302,1327,1,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10763603109415485,11523717051643376),(1359848396685639,2719696793371278),(11839963420357033,12916323731298582),(-4453271721390646,-2719696793371279),(2152720621883097,3962666151231533)]),((302,1327,2,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10763603109415485,11523717051643376),(1359848396685639,2719696793371278),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L1253S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1253S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1253S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L1254S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1254S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1254S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L1254S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1254S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1254S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L1254S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1254S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1254S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L1254S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1254S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1254S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP302L1254S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1254S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1254S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP302L1255S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1255S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1255S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP302L1255S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1255S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1255S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP302L1260S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1260S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1260S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP302L1261S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1261S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1261S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP302L1261S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1261S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1261S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP302L1270S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1270S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1270S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP302L1318S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1318S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1318S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP302L1327S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1327S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1327S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP302L1327S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1327S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1327S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP302L1327S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1327S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1327S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0007
