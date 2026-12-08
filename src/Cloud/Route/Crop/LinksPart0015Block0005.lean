import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0005
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,2401,1,0),[(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(0,3537118876014220),(-7099650993692243,-5439393586742557),(12916323731298582,13675340236369276),(-5439393586742557,-3342948504651200),(13230066819195363,14717761420518960),(-3163440788111736,0),(3140479635771549,4305441243766194)]),((15,2471,0,0),[(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13992684042240130,14173771981816848),(-15313896057722559,-10878787173485114),(15345791631147507,17221764975064777),(-8593072012014034,-5439393586742557),(2152720621883097,4305441243766194)]),((15,2519,0,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4744163905066118,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-2719696793371279,0),(0,3791417676120695)]),((15,2519,1,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4744139405484145,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,2519,2,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4606259361020391,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,2529,0,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8118303259872577),(-10878787173485114,-8159090380113836),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,2537,0,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-2719696793371279,0),(0,3957934129031062)]),((15,2537,1,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4605306039051269,8610882487532388),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,2537,2,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4427610571001858,8610882487532388),(-10878787173485114,-8159090380113836),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,2552,0,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4785543699018338,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,2826,0,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10724679038268078),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,3108,4,0),[(0,9432317002704587),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17111377064454314),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((15,3635,0,0),[(14148475504056880,15327515129394953),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6785716953171262),(-13598483966856393,-10878787173485114),(5380962804313141,8610882487532388),(-5439393586742557,-2719696793371279),(0,3869180790454546)]),((15,3635,5,0),[(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4733413632611599,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,3644,3,0),[(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4571152901205113,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((15,3644,7,0),[(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6065586328723136,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15333912936770355),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L2401S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2401S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2401S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L2471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2471S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L2519S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2519S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2519S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L2519S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2519S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2519S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L2519S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2519S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2519S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L2529S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2529S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2529S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L2537S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2537S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2537S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L2537S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2537S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2537S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L2537S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2537S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2537S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L2552S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2552S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2552S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP15L2826S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2826S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2826S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP15L3108S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3108S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3108S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP15L3635S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3635S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3635S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP15L3635S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3635S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3635S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP15L3644S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3644S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3644S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP15L3644S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3644S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3644S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0005
