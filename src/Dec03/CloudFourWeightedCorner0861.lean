import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0861
def c8563 : Cut := ⟨8563,[(0,2358079250676146),(435065621749749076,436834181187756186),(0,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9110147939342979,14467325252440142),(-5439393586742557,0),(0,8610882487532388)]⟩
def f8563 : AnnotatedLeaf := [⟨⟨6812904283401772,[2, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨11608963707406035,[2, 6, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21721767487340899,[8, 2, 6, 10, 1, 11]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7510757149731566,[2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24403201410047661,[2, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t8563 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done)
def c8611 : Cut := ⟨8611,[(56593902016227524,58951981266903670),(339563412097365133,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,2152720621883097)]⟩
def f8611 : AnnotatedLeaf := [⟨⟨24373843513285790,[10, 0, 2, 1, 8]⟩,.terminal⟩,⟨⟨9345197730769671,[2, 1, 4, 11, 6]⟩,.terminal⟩,⟨⟨7217746191778749,[2, 12, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7028538658201443,[2, 7, 12, 1, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨24092267943892282,[2, 7, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t8611 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (1,2) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)) .done)
def c8639 : Cut := ⟨8639,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8639 : AnnotatedLeaf := [⟨⟨27772055600789758,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12741481587116403,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4282094218727841,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15024971103396944,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12236991527896988,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t8639 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))))
def c8712 : Cut := ⟨8712,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-27576441238315)]⟩
def f8712 : AnnotatedLeaf := [⟨⟨7953181697867595,[4, 7, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9620970492488532,[9, 8, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨19587711079350318,[4, 7, 8, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2569151041488289,[9, 8, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32326579726733200,[8, 5, 10, 1, 11, 6, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t8712 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)) .done)
def c9227 : Cut := ⟨9227,[(66026219018932111,70742377520284405),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9227 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9227 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,0) .done .done) .done))))
def c9235 : Cut := ⟨9235,[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9235 : AnnotatedLeaf := [⟨⟨22190129094393286,[0, 9, 7, 8, 10, 1, 11, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨19925982356084827,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5646414838240741,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20938149294686559,[0, 9, 7, 8, 3, 6, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3356918454522521,[8, 3, 6, 0, 9]⟩,.terminal⟩]
def t9235 : CornerProof.Search := (.branch (2,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done) .done)
def c9348 : Cut := ⟨9348,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9348 : AnnotatedLeaf := [⟨⟨13478143893702973,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16088802054912149,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4736925071226662,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨17899415486099722,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19854307531986428,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t9348 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done))
def c9432 : Cut := ⟨9432,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,0),(-4305441243766195,0)]⟩
def f9432 : AnnotatedLeaf := [⟨⟨25103606124012715,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨12721449444600153,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10563263902727625,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15767469933268888,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7901804633318553,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t9432 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) (.branch (0,0) .done .done))
def cuts : List Cut := [c8563,c8611,c8639,c8712,c9227,c9235,c9348,c9432]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8563,t8563,c8563.box),(f8611,t8611,c8611.box),(f8639,t8639,c8639.box),(f8712,t8712,c8712.box),(f9227,t9227,c9227.box),(f9235,t9235,c9235.box),(f9348,t9348,c9348.box),(f9432,t9432,c9432.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8563 : FifthStrict.CornerKernel.rawCheck f8563 t8563 c8563.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8563 : StrictCut c8563 := physical c8563 f8563 t8563 check8563
theorem check8611 : FifthStrict.CornerKernel.rawCheck f8611 t8611 c8611.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8611 : StrictCut c8611 := physical c8611 f8611 t8611 check8611
theorem check8639 : FifthStrict.CornerKernel.rawCheck f8639 t8639 c8639.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8639 : StrictCut c8639 := physical c8639 f8639 t8639 check8639
theorem check8712 : FifthStrict.CornerKernel.rawCheck f8712 t8712 c8712.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8712 : StrictCut c8712 := physical c8712 f8712 t8712 check8712
theorem check9227 : FifthStrict.CornerKernel.rawCheck f9227 t9227 c9227.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9227 : StrictCut c9227 := physical c9227 f9227 t9227 check9227
theorem check9235 : FifthStrict.CornerKernel.rawCheck f9235 t9235 c9235.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9235 : StrictCut c9235 := physical c9235 f9235 t9235 check9235
theorem check9348 : FifthStrict.CornerKernel.rawCheck f9348 t9348 c9348.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9348 : StrictCut c9348 := physical c9348 f9348 t9348 check9348
theorem check9432 : FifthStrict.CornerKernel.rawCheck f9432 t9432 c9432.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9432 : StrictCut c9432 := physical c9432 f9432 t9432 check9432
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8563
  · exact area8611
  · exact area8639
  · exact area8712
  · exact area9227
  · exact area9235
  · exact area9348
  · exact area9432
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0861
