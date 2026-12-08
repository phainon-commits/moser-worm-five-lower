import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0036
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,7893,7,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,-676545868118343),(-2719696793371279,0),(-2152720621883098,0)]),((513,7893,8,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-263157215730274),(-2719696793371279,0),(-2152720621883098,0)]),((513,7893,16,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,-3809684996785),(-2719696793371279,0),(-2152720621883098,0)]),((513,7916,4,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2110871732993690,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7936,1,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2036001731060462,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7942,0,0),[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-8159090380113836,-7479166181771017),(-3229080932824647,-2185700662098316),(-2039772595028460,-1869791545442755),(-538180155470775,0)]),((513,7948,2,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1705141361699972,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1204880794515716),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,7948,8,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2091381594958311,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,7951,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1266358172021055),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,7952,0,0),[(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1883630544147711,-1614540466412324),(-8839014578456656,-8159090380113836),(-3229080932824647,-2172259759082421),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7952,1,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2236943699522448),(-2039772595028460,-1359848396685640),(-538180155470775,0)]),((513,7963,1,0),[(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2287548306663404),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,7967,1,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-663842114289457),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,7967,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-679655153301080),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,7967,10,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-81977763009129),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,7972,0,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-2152720621883098,-1883630544147711),(-8159090380113836,-5439393586742557),(-4305441243766195,-2324286150407701),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L7893S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7893S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7893S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L7893S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7893S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7893S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L7893S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7893S16O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7893S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L7916S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7916S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7916S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L7936S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7936S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7936S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L7942S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7942S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7942S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L7948S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7948S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7948S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L7948S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7948S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7948S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L7951S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7951S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7951S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L7952S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7952S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7952S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L7952S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7952S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7952S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L7963S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7963S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7963S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L7967S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7967S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7967S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L7967S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7967S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7967S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L7967S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7967S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7967S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L7972S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L7972S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L7972S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0036
