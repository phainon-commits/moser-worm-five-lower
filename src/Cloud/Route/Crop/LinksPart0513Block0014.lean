import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0014
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4775,1,0),[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2651684152374669),(-2889677842956984,-2719696793371279),(-538180155470775,0)]),((513,4777,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2325833947527636),(-2889677842956984,-2719696793371279),(-538180155470775,0)]),((513,4777,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2325833947527636),(-2889677842956984,-2719696793371279),(-538180155470775,0)]),((513,4777,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2277980499327048),(-2889677842956984,-2719696793371279),(-538180155470775,0)]),((513,4778,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1110579021198279),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4780,1,0),[(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2219866049735459),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4780,2,0),[(58362461454234633,58951981266903670),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2366798689738198),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4780,3,0),[(58362461454234633,58951981266903670),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2874844359382311),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4780,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-378287957180314),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4780,7,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-1996079662235629,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-359388691416046),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4789,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-1612143110258681,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4790,1,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-1735861675766161,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,4793,1,0),[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-1605779704129191),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4793,2,0),[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2194008902690889),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4793,3,0),[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-385191074689147),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,4793,4,0),[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-888294313958198),(-4079545190056918,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4775S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4775S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4775S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4777S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4777S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4777S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4777S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4777S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4777S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4777S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4777S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4777S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4778S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4778S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4778S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4780S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4780S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4780S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4780S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4780S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4780S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4780S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4780S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4780S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4780S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4780S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4780S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4780S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4780S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4780S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4789S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4789S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4789S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L4790S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4790S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4790S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L4793S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4793S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4793S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L4793S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4793S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4793S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L4793S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4793S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4793S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4793S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4793S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4793S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0014
