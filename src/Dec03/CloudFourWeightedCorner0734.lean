import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0734
def c9115 : Cut := ⟨9115,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f9115 : AnnotatedLeaf := [⟨⟨14378400359110621,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17392005814172593,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21761464542061016,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17740766515219964,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨784956807363739,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t9115 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)
def c9211 : Cut := ⟨9211,[(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f9211 : AnnotatedLeaf := [⟨⟨25973843885768920,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3831872106450280,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2357824492861526,[0, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5910211709233290,[0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33983841843613917,[0, 9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t9211 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (0,3) (.branch (1,0) .done .done) .done) .done))
def c9213 : Cut := ⟨9213,[(16506554754733027,18864634005409174),(311266461089251372,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(9213938977219270,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f9213 : AnnotatedLeaf := [⟨⟨3706722120543958,[5, 0, 9, 1, 11, 8]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨716130419888833,[2, 1, 11, 4, 6]⟩,.terminal⟩,⟨⟨4596346042116969,[9, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17710914278959297,[2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨45327481176418875,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t9213 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) .done .done) .done) .done))
def c9226 : Cut := ⟨9226,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9226 : AnnotatedLeaf := [⟨⟨612718835973897,[0, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27837165041257469,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23555410790257959,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15802976513100882,[0, 9, 7, 2, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4249322857337727,[8, 1, 6, 12, 0, 7]⟩,(.rotate 1 .terminal)⟩]
def t9226 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,1) .done .done) .done) .done))
def c9347 : Cut := ⟨9347,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8141015092937391,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9347 : AnnotatedLeaf := [⟨⟨9938385491262297,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24050112858193539,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10306809124106789,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4400988388481387,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23361298175883921,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t9347 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done)))
def c9512 : Cut := ⟨9512,[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9512 : AnnotatedLeaf := [⟨⟨139671684621584,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨16888034352449007,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨5044896495001089,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨49105829698429666,[2, 10, 11, 4, 0]⟩,.terminal⟩,⟨⟨879161807426587,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t9512 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)
def c9867 : Cut := ⟨9867,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f9867 : AnnotatedLeaf := [⟨⟨4338039086164597,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3339326094001993,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19398818706479722,[6, 2, 7, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨4821896173927825,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40159513977353797,[2, 7, 1, 8, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t9867 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done)
def c9999 : Cut := ⟨9999,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-17678029156913310,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,6458161865649291)]⟩
def f9999 : AnnotatedLeaf := [⟨⟨591468691816861,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22890368003834459,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4407780032892244,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27714016983559152,[2, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16453960325825218,[7, 0, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9999 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (2,1) .done .done) (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c9115,c9211,c9213,c9226,c9347,c9512,c9867,c9999]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9115,t9115,c9115.box),(f9211,t9211,c9211.box),(f9213,t9213,c9213.box),(f9226,t9226,c9226.box),(f9347,t9347,c9347.box),(f9512,t9512,c9512.box),(f9867,t9867,c9867.box),(f9999,t9999,c9999.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9115 : FifthStrict.CornerKernel.rawCheck f9115 t9115 c9115.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9115 : StrictCut c9115 := physical c9115 f9115 t9115 check9115
theorem check9211 : FifthStrict.CornerKernel.rawCheck f9211 t9211 c9211.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9211 : StrictCut c9211 := physical c9211 f9211 t9211 check9211
theorem check9213 : FifthStrict.CornerKernel.rawCheck f9213 t9213 c9213.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9213 : StrictCut c9213 := physical c9213 f9213 t9213 check9213
theorem check9226 : FifthStrict.CornerKernel.rawCheck f9226 t9226 c9226.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9226 : StrictCut c9226 := physical c9226 f9226 t9226 check9226
theorem check9347 : FifthStrict.CornerKernel.rawCheck f9347 t9347 c9347.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9347 : StrictCut c9347 := physical c9347 f9347 t9347 check9347
theorem check9512 : FifthStrict.CornerKernel.rawCheck f9512 t9512 c9512.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9512 : StrictCut c9512 := physical c9512 f9512 t9512 check9512
theorem check9867 : FifthStrict.CornerKernel.rawCheck f9867 t9867 c9867.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9867 : StrictCut c9867 := physical c9867 f9867 t9867 check9867
theorem check9999 : FifthStrict.CornerKernel.rawCheck f9999 t9999 c9999.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9999 : StrictCut c9999 := physical c9999 f9999 t9999 check9999
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9115
  · exact area9211
  · exact area9213
  · exact area9226
  · exact area9347
  · exact area9512
  · exact area9867
  · exact area9999
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0734
