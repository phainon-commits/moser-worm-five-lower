import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0776Block0000
import Cloud.Route.Crop.Target0776
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0776Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((776,132,0,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-23528285236940950),(5919981710178516,6458161865649291),(-24555149907113787,-21944036341910291),(-894508560868030,-11542905988935),(-5439393586742557,0),(-2843079210202572,0)]),((776,132,1,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,5919981710178516),(-25940919041670735,-21757574346970227),(-1963776242828426,0),(-5439393586742557,0),(-3667030416140543,0)]),((776,132,2,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,5919981710178516),(-26675936765047096,-21757574346970227),(-2518972078555316,0),(-5439393586742557,0),(-3796558985455302,0)]),((776,132,3,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4843621399236968,5381801554707742),(-27196967933712784,-21757574346970227),(-3400490816946129,0),(-5439393586742557,0),(-4257244801417986,0)]),((776,132,4,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-27196967933712784,-21757574346970227),(-3916858418125682,0),(-5439393586742557,0),(-4305441243766195,0)]),((776,179,0,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(-3052543430311425,0)]),((776,179,1,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(-3235801024044623,0)]),((776,179,2,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-3692319028768154,0)]),((776,179,3,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-3892586538149946,0)]),((776,179,4,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4093331789380210,0)]),((776,179,5,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,538180155470774),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4291754624354631,0)]),((776,192,0,0),[(61310060517579817,62489100142917890),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(1076360310941548,1614540466412322),(-16318180760227671,-10878787173485114),(-4305441243766195,-967295377757621),(-5439393586742557,0),(-3155982827128811,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0776.rows batchQueries = true := by native_decide
theorem linksP776L132S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L132S0O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L132S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP776L132S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L132S1O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L132S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP776L132S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L132S2O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L132S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP776L132S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L132S3O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L132S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP776L132S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L132S4O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L132S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP776L179S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L179S0O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L179S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP776L179S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L179S1O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L179S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP776L179S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L179S2O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L179S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP776L179S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L179S3O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L179S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP776L179S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L179S4O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L179S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP776L179S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L179S5O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L179S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP776L192S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P776L192S0O0.localLedger k = some b → Target0776.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P776L192S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0776Block0000
