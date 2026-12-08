import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0010
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,807,2,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6187053094416932,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((577,809,1,0),[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6389456390886008,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((577,810,1,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6424051962359558,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((577,815,0,0),[(62489100142917890,63078619955586927),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-3229080932824647,-2959990855089260),(-2719696793371279,-1359848396685640),(-5792078760185255,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((577,820,0,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2959990855089260),(-2719696793371279,-1359848396685640),(-6178622355914495,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((577,828,1,0),[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(0,679924198342819),(-2825445816221567,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3300215469082947),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,828,2,0),[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(0,679924198342819),(-2959990855089260,-2825445816221567),(-4759469388399738,-4079545190056918),(-4305441243766195,-3344758591413433),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,828,3,0),[(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3094535893956954,-2959990855089260),(-4759469388399738,-4079545190056918),(-4305441243766195,-3251559299284777),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,828,4,0),[(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-3094535893956954),(-4759469388399738,-4079545190056918),(-4305441243766195,-3297253901967988),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,828,5,0),[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(0,679924198342819),(-3094535893956954,-2959990855089260),(-4759469388399738,-4079545190056918),(-4305441243766195,-3390894907148097),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,828,6,0),[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-3094535893956954),(-4759469388399738,-4079545190056918),(-4305441243766195,-3437031943458701),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,828,7,0),[(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3094535893956954,-2959990855089260),(-5439393586742557,-4759469388399738),(-4305441243766195,-3631529801285876),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,828,8,0),[(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-3094535893956954),(-5439393586742557,-4759469388399738),(-4305441243766195,-3638109380197480),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,839,0,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(849905247928524,1019886297514229),(-3229080932824647,-3094535893956954),(-4079545190056918,-2719696793371279),(-4305441243766195,-3868889677774632),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((577,839,1,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(679924198342819,849905247928524),(-3229080932824647,-3094535893956954),(-4079545190056918,-2719696793371279),(-4305441243766195,-3830975133519696),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((577,839,3,0),[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(0,3537118876014220),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3309242844464019),(-1359848396685640,0),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L807S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L807S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L807S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L809S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L809S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L809S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L810S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L810S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L810S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L815S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L815S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L815S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L820S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L820S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L820S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L828S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L828S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L828S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L828S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L828S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L828S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L828S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L828S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L828S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L828S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L839S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L839S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L839S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L839S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L839S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L839S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L839S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L839S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L839S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0010
