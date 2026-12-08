import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0008
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,4162,11,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11611899694075112),(-21757574346970227,-16318180760227671),(10783806617631839,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,12,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11703804831814847),(-21581300575251184,-16318180760227671),(10629055008100045,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,13,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9107233209664145,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,14,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9205248110802356,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,18,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17056995918809830),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,20,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16934995206344214),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,21,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-20226787142684128,-16318180760227671),(11228082037128326,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15043980560247468),(-8159090380113836,-5439393586742557),(65372090463088,2152720621883097)]),((15,4162,22,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15876943288895822),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,23,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-15210654819288777),(10763603109415485,11255652713759119),(-17479312507099199,-16318180760227671),(12371791698913364,12916323731298582),(-7660839859515268,-5439393586742557),(0,2152720621883097)]),((15,4162,24,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(10319924326797632,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,25,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21670973368727624,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,26,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11533403754009895),(-16318180760227671,-10878787173485114),(10763455391347707,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,27,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11661020635354827),(-16318180760227671,-10878787173485114),(10563509979411265,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,28,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9169317312111283,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,4162,29,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9168491532083609,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L4162S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S8O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S8O0.localLedger at h
  simp at h
theorem linksP15L4162S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L4162S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S12O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L4162S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S13O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L4162S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S14O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L4162S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S18O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L4162S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S20O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L4162S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S21O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L4162S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S22O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L4162S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S23O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L4162S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S24O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP15L4162S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S25O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP15L4162S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S26O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP15L4162S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S27O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP15L4162S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S28O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP15L4162S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4162S29O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4162S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0008
