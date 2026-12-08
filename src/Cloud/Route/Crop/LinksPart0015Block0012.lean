import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0012
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,4511,1,0),[(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,13703612033390057),(-20356928201548209,-16318180760227671),(13130950157444312,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,4511,2,0),[(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,13703612033390057),(-19588183921282396,-16318180760227671),(12916323731298582,15836820179383623),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,4511,3,0),[(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,13703612033390057),(-16318180760227671,-10878787173485114),(12916323731298582,16073788062560813),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,4520,0,0),[(9432317002704587,14148475504056880),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,13454503886769356),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10064705696202517,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4520,2,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,14246962321233052),(-19528943211495994,-16318180760227671),(12916323731298582,17221764975064777),(-9164530526139345,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4520,3,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,13503386317412807),(-16318180760227671,-10878787173485114),(8905683795684418,12916323731298582),(-9688322221232626,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4520,4,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,14305868683783118),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4520,5,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,14246858558297638),(-19528823595889891,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-820016140727560),(2152720621883097,4305441243766194)]),((15,4520,6,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8694844716681322,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((15,4520,8,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(8912308050304325,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((15,4520,9,0),[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(12916323731298582,16321762022651355),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((15,4534,1,0),[(9432317002704587,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,14342408369143811),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4534,2,0),[(9432317002704587,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,14342408369143811),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4534,3,0),[(9432317002704587,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,14342408369143811),(-15636623286443989,-10878787173485114),(12916323731298582,16443981069626906),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4534,4,0),[(9432317002704587,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,13523956598782814),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4534,5,0),[(9432317002704587,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,14342408369143811),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L4511S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4511S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4511S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L4511S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4511S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4511S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L4511S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4511S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4511S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L4520S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L4520S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L4520S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L4520S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L4520S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L4520S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L4520S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S8O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP15L4520S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4520S9O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4520S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP15L4534S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4534S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4534S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP15L4534S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4534S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4534S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP15L4534S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4534S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4534S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP15L4534S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4534S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4534S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP15L4534S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4534S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4534S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0012
