import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0746
def c20806 : Cut := ⟨20806,[(11790396253380733,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,14750152750190890),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f20806 : AnnotatedLeaf := [⟨⟨8875491015264180,[2, 6, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5772244258907968,[8, 12, 0, 2, 1, 11, 7]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1987317891146180,[9, 6, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6149366468331937,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49273174404277669,[4, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t20806 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)
def c21053 : Cut := ⟨21053,[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]⟩
def f21053 : AnnotatedLeaf := [⟨⟨26814853718289055,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21115798429703003,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17634209240625385,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨784123676676516,[2, 10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5708608972633975,[2, 1, 4, 12, 0, 5]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩]
def t21053 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))
def c21088 : Cut := ⟨21088,[(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f21088 : AnnotatedLeaf := [⟨⟨12514143133259954,[0, 9, 8, 5, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨10094345578703701,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨4961578455697957,[0, 2, 10, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31087539597418240,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13399987272848081,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t21088 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))
def c21141 : Cut := ⟨21141,[(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-11988221199514131,-4349390611521807),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f21141 : AnnotatedLeaf := [⟨⟨39120110605401934,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨11510271248711086,[0, 9, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨955356227059071,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12300332687309110,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8171523269446733,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21141 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c21242 : Cut := ⟨21242,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21242 : AnnotatedLeaf := [⟨⟨16965241741729604,[7, 9, 5, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8509538813780001,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8099414586574632,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26836218578748518,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11647180317095179,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21242 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))
def c21476 : Cut := ⟨21476,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f21476 : AnnotatedLeaf := [⟨⟨2565151121878093,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1341775161808850,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11043793936698997,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24491405933496578,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32615467884045416,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t21476 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done .done))))
def c21515 : Cut := ⟨21515,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f21515 : AnnotatedLeaf := [⟨⟨32412818287690610,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨2517933947315945,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13692298716588024,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14715055600520297,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8719487485813058,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t21515 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)
def c21570 : Cut := ⟨21570,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-4759469388399738,-4079545190056918),(0,2152720621883097)]⟩
def f21570 : AnnotatedLeaf := [⟨⟨22623820190074324,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22719637406651972,[9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10927218811820261,[9, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨1842537755592542,[2, 1, 8, 5, 12, 9]⟩,.terminal⟩,⟨⟨13944379873788835,[2, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t21570 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def cuts : List Cut := [c20806,c21053,c21088,c21141,c21242,c21476,c21515,c21570]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20806,t20806,c20806.box),(f21053,t21053,c21053.box),(f21088,t21088,c21088.box),(f21141,t21141,c21141.box),(f21242,t21242,c21242.box),(f21476,t21476,c21476.box),(f21515,t21515,c21515.box),(f21570,t21570,c21570.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20806 : FifthStrict.CornerKernel.rawCheck f20806 t20806 c20806.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20806 : StrictCut c20806 := physical c20806 f20806 t20806 check20806
theorem check21053 : FifthStrict.CornerKernel.rawCheck f21053 t21053 c21053.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21053 : StrictCut c21053 := physical c21053 f21053 t21053 check21053
theorem check21088 : FifthStrict.CornerKernel.rawCheck f21088 t21088 c21088.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21088 : StrictCut c21088 := physical c21088 f21088 t21088 check21088
theorem check21141 : FifthStrict.CornerKernel.rawCheck f21141 t21141 c21141.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21141 : StrictCut c21141 := physical c21141 f21141 t21141 check21141
theorem check21242 : FifthStrict.CornerKernel.rawCheck f21242 t21242 c21242.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21242 : StrictCut c21242 := physical c21242 f21242 t21242 check21242
theorem check21476 : FifthStrict.CornerKernel.rawCheck f21476 t21476 c21476.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21476 : StrictCut c21476 := physical c21476 f21476 t21476 check21476
theorem check21515 : FifthStrict.CornerKernel.rawCheck f21515 t21515 c21515.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21515 : StrictCut c21515 := physical c21515 f21515 t21515 check21515
theorem check21570 : FifthStrict.CornerKernel.rawCheck f21570 t21570 c21570.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21570 : StrictCut c21570 := physical c21570 f21570 t21570 check21570
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20806
  · exact area21053
  · exact area21088
  · exact area21141
  · exact area21242
  · exact area21476
  · exact area21515
  · exact area21570
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0746
