import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0272Block0000
import Cloud.Route.Crop.Target0272
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0272Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((272,282,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-13454503886769358,-12916323731298583),(-10878787173485114,-5439393586742557),(-16397146515806014,-12916323731298583),(0,2719696793371278),(-7725389052254444,-4305441243766195)]),((272,282,1,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-13992684042240132,-13454503886769358),(-10878787173485114,-5439393586742557),(-16917290655489095,-12916323731298583),(0,2719696793371278),(-7806737031891682,-4305441243766195)]),((272,282,2,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-14192666924125474,-10878787173485114),(-14270517948724051,-13992684042240132),(-10878787173485114,-5439393586742557),(-17037540368419590,-12916323731298583),(0,2719696793371278),(-6523984316075118,-4305441243766195)]),((272,295,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-13454503886769358,-12916323731298583),(-10878787173485114,-5439393586742557),(-16906951111320593,-12916323731298583),(0,2719696793371278),(-8202675496731587,-4305441243766195)]),((272,295,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-13992684042240132,-13454503886769358),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8541853474171875,-4305441243766195)]),((272,295,2,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,-1957488497172675),(-14972156432814223,-12916323731298583),(-8204028738347619,-5439393586742557),(-15639568280312319,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,295,6,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,14148475504056880),(-5439393586742557,-910705666855875),(-15069044353181680,-12916323731298583),(-9074800086587675,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8087876220214121,-4305441243766195)]),((272,295,7,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,14148475504056880),(-5439393586742557,-910705666855875),(-15069044353181680,-12916323731298583),(-9074800086587675,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,301,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-11166976476808223),(-11301783264886261,-10763603109415486),(-16030608269909525,-10878787173485114),(-15993448168664165,-12916323731298583),(0,2719696793371278),(-3484539515207908,0)]),((272,301,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10934247741888285),(-11839963420357035,-11301783264886261),(-16264947492056211,-10878787173485114),(-16439723906971145,-12916323731298583),(0,2719696793371278),(-3741109946267176,0)]),((272,301,2,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12378143575827809,-11839963420357035),(-16318180760227671,-10878787173485114),(-16876989563719623,-12916323731298583),(0,2719696793371278),(-3990512808447490,0)]),((272,316,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-17166449242425621,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,316,4,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-17166449242425621,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,316,9,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17054839955596215,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,322,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3643041722509377,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0272.rows batchQueries = true := by native_decide
theorem linksP272L282S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L282S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L282S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP272L282S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L282S1O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L282S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP272L282S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L282S2O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L282S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP272L295S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L295S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L295S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP272L295S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L295S1O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L295S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP272L295S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L295S2O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L295S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP272L295S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L295S6O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L295S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP272L295S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L295S7O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L295S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP272L301S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L301S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L301S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP272L301S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L301S1O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L301S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP272L301S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L301S2O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L301S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP272L301S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L301S3O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L301S3O0.localLedger at h
  simp at h
theorem linksP272L316S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L316S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L316S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP272L316S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L316S4O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L316S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP272L316S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L316S9O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L316S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP272L322S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L322S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L322S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0272Block0000
