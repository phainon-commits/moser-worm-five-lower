import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0001
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,869,11,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12750447870399213,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((832,869,14,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12336492845322006,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((832,869,16,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-12847544037213440,-11142842947413040),(-5439393586742557,-2719696793371279),(-12916323731298583,-10305631703020209),(-2719696793371279,0),(-2152720621883098,-299725724128582)]),((832,869,17,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-10562971709183801),(-2719696793371279,0),(-2152720621883098,0)]),((832,869,18,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]),((832,875,0,0),[(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-10763603109415486,-8873973410276147),(-1359848396685640,0),(-2152720621883098,-1883630544147711)]),((832,875,1,0),[(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8691215175669631),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]),((832,908,2,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4785336893723450),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,3,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4857652453948033),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,4,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4857652453948033),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,5,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,6,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,7,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4640307294779252),(-2719696793371279,0),(-2152720621883098,0)]),((832,908,8,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4640307294779252),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L869S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S9O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S9O0.localLedger at h
  simp at h
theorem linksP832L869S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S11O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP832L869S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S12O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S12O0.localLedger at h
  simp at h
theorem linksP832L869S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S14O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP832L869S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S16O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP832L869S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S17O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP832L869S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S18O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP832L875S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L875S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L875S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP832L875S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L875S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L875S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP832L908S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP832L908S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP832L908S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP832L908S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S5O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP832L908S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S6O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP832L908S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S7O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP832L908S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L908S8O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L908S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0001
