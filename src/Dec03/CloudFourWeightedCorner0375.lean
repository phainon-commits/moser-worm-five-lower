import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0375
def c8775 : Cut := ⟨8775,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f8775 : AnnotatedLeaf := [⟨⟨295913012712847,[0, 9, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12050711995022018,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8869020675665138,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25024788446790119,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25817159907737811,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t8775 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) .done)
def c8902 : Cut := ⟨8902,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8902 : AnnotatedLeaf := [⟨⟨5950345189088685,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8169631389145635,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10534929116834726,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2639186264452762,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44763502078406125,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8902 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) .done)
def c9071 : Cut := ⟨9071,[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(-2719696793371279,-2039772595028460),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f9071 : AnnotatedLeaf := [⟨⟨4720976703332458,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨948412756349163,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨31434172550045926,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29404009647860520,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5550022380339866,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t9071 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c9072 : Cut := ⟨9072,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(-6799241983428197,-6119317785085377),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f9072 : AnnotatedLeaf := [⟨⟨36037983353397487,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18338457002253264,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨490423120331009,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2112512196179557,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15078218365766618,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩]
def t9072 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done .done) .done)
def c9101 : Cut := ⟨9101,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-9357503645276676),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9101 : AnnotatedLeaf := [⟨⟨12233507915750216,[5, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨16387660061493326,[2, 1, 4, 0, 9]⟩,.terminal⟩,⟨⟨3805887633637045,[5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28927438404408214,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10703100022639133,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t9101 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c9237 : Cut := ⟨9237,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9237 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9237 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c9239 : Cut := ⟨9239,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9239 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9239 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c9240 : Cut := ⟨9240,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9240 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9240 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def cuts : List Cut := [c8775,c8902,c9071,c9072,c9101,c9237,c9239,c9240]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8775,t8775,c8775.box),(f8902,t8902,c8902.box),(f9071,t9071,c9071.box),(f9072,t9072,c9072.box),(f9101,t9101,c9101.box),(f9237,t9237,c9237.box),(f9239,t9239,c9239.box),(f9240,t9240,c9240.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8775 : FifthStrict.CornerKernel.rawCheck f8775 t8775 c8775.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8775 : StrictCut c8775 := physical c8775 f8775 t8775 check8775
theorem check8902 : FifthStrict.CornerKernel.rawCheck f8902 t8902 c8902.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8902 : StrictCut c8902 := physical c8902 f8902 t8902 check8902
theorem check9071 : FifthStrict.CornerKernel.rawCheck f9071 t9071 c9071.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9071 : StrictCut c9071 := physical c9071 f9071 t9071 check9071
theorem check9072 : FifthStrict.CornerKernel.rawCheck f9072 t9072 c9072.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9072 : StrictCut c9072 := physical c9072 f9072 t9072 check9072
theorem check9101 : FifthStrict.CornerKernel.rawCheck f9101 t9101 c9101.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9101 : StrictCut c9101 := physical c9101 f9101 t9101 check9101
theorem check9237 : FifthStrict.CornerKernel.rawCheck f9237 t9237 c9237.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9237 : StrictCut c9237 := physical c9237 f9237 t9237 check9237
theorem check9239 : FifthStrict.CornerKernel.rawCheck f9239 t9239 c9239.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9239 : StrictCut c9239 := physical c9239 f9239 t9239 check9239
theorem check9240 : FifthStrict.CornerKernel.rawCheck f9240 t9240 c9240.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9240 : StrictCut c9240 := physical c9240 f9240 t9240 check9240
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8775
  · exact area8902
  · exact area9071
  · exact area9072
  · exact area9101
  · exact area9237
  · exact area9239
  · exact area9240
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0375
