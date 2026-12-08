import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0006
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,1797,4,0),[(0,2358079250676146),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-16502532188238364),(7534522176590839,8610882487532388),(-16199205025559767,-10878787173485114),(8838593852179465,12005204453852930),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]),((525,1883,2,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8408612497612283),(-16318180760227671,-10878787173485114),(5698762734754257,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1883,4,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(6458161865649291,8352517101805637),(-16318180760227671,-10878787173485114),(6671764353383742,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1883,5,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5087220022217528,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),((525,1884,0,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-19037877553598949,-16698017955679799),(6458161865649291,6996342021120065),(-18658555930232161,-16318180760227671),(10101829048074916,11566855050890122),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]),((525,1884,1,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8628925709079485,11607535886180175),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]),((525,1884,2,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-17008989708509881),(6458161865649291,7534522176590839),(-20909617153578520,-16318180760227671),(8762834659535809,11795713572434283),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]),((525,1884,3,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-17111942716567511),(6458161865649291,7534522176590839),(-20982367221095152,-16318180760227671),(8610882487532388,12393125070204234),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549)]),((525,1884,4,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,12839662377577572),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]),((525,1884,5,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12837100009533583),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L1797S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1797S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1797S2O0.localLedger at h
  simp at h
theorem linksP525L1797S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1797S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1797S3O0.localLedger at h
  simp at h
theorem linksP525L1797S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1797S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1797S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L1883S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1883S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1883S0O0.localLedger at h
  simp at h
theorem linksP525L1883S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1883S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1883S1O0.localLedger at h
  simp at h
theorem linksP525L1883S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1883S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1883S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L1883S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1883S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1883S3O0.localLedger at h
  simp at h
theorem linksP525L1883S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1883S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1883S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L1883S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1883S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1883S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L1884S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L1884S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L1884S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L1884S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L1884S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L1884S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L1884S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S6O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0006
