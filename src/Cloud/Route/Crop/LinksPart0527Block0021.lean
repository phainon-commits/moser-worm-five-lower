import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0021
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2253,0,0),[(3537118876014219,4126638688683256),(314361440105763814,314803579965265592),(7074237752028440,8842797190035550),(-19887782801527474,-19717801751941769),(8610882487532388,9687242798473936),(-13938446066027803,-13598483966856393),(12647233653563194,12916323731298582),(-5439393586742557,-4759469388399738),(2152720621883097,3137237764615784)]),((527,2260,0,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-20057763851113179,-19717801751941769),(8610882487532388,10562907577925109),(-14958332363542032,-13598483966856393),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2260,1,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10628281109540078),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2260,2,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10607043574849280),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2260,3,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,10628281109540078),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2260,4,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,10607043574849280),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2260,5,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,10628281109540078),(-16318180760227671,-14958332363542032),(10872918082450724,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2260,6,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,10607043574849280),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2260,7,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-20397725950284588,-19717801751941769),(8610882487532388,10607043574849280),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2260,8,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-20397725950284588,-19717801751941769),(8610882487532388,9859134747899534),(-16318180760227671,-13598483966856393),(11174818504767371,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]),((527,2263,6,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9899710379102291),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2263,10,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,10526209365857532),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6268997710932804)]),((527,2263,11,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9880038655929937),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6170417878257336)]),((527,2270,0,0),[(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-20057763851113179,-19717801751941769),(9687242798473936,10246288671450274),(-13598483966856393,-12238635570170754),(11668412303351237,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2270,1,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,9116525756991277),(-13598483966856393,-10878787173485114),(11068807372418771,12177930830217486),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2270,4,0),[(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-20397725950284588,-19717801751941769),(8610882487532388,10336055860374904),(-13598483966856393,-10878787173485114),(10810439824964198,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2253S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2253S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2253S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2260S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2260S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2260S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2260S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2260S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2260S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2260S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2260S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2260S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2260S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2260S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2263S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2263S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2263S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2263S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2263S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2263S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2263S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2263S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2263S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2270S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2270S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2270S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2270S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2270S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2270S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2270S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2270S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2270S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0021
