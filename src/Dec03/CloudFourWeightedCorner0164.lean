import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0164
def c20618 : Cut := ⟨20618,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-1207100168412084)]⟩
def f20618 : AnnotatedLeaf := [⟨⟨15475684508182036,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18436755287472070,[6, 2, 1, 11, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4765409073096475,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23600584632663885,[6, 2, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9779160536513467,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20618 : CornerProof.Search := (.branch (1,0) .done .done)
def c20622 : Cut := ⟨20622,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f20622 : AnnotatedLeaf := [⟨⟨10646959529425578,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19487760010148068,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6307278169957542,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21477835115062591,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14137761213334154,[0, 9, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20622 : CornerProof.Search := (.branch (0,3) .done .done)
def c20625 : Cut := ⟨20625,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20625 : AnnotatedLeaf := [⟨⟨11198500460419218,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16800139435902371,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2909604945655812,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2454531118776915,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨38694818077173617,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20625 : CornerProof.Search := (.branch (1,3) .done .done)
def c20634 : Cut := ⟨20634,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f20634 : AnnotatedLeaf := [⟨⟨13860791047092206,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5595821544142049,[4, 0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33833465499134512,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3824040310669485,[4, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14943475636889681,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def t20634 : CornerProof.Search := (.branch (2,3) .done .done)
def c20701 : Cut := ⟨20701,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f20701 : AnnotatedLeaf := [⟨⟨26398701008651284,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨5025974886337773,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5428126012820439,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22127026601969609,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13077765528148828,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20701 : CornerProof.Search := (.branch (2,3) .done .done)
def c20702 : Cut := ⟨20702,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20702 : AnnotatedLeaf := [⟨⟨4265807689282081,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨18712630596216569,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21098239630262384,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20351396463817708,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7629519658349192,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20702 : CornerProof.Search := (.branch (1,3) .done .done)
def c20886 : Cut := ⟨20886,[(69563337894946331,70742377520284405),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f20886 : AnnotatedLeaf := [⟨⟨17846146189131243,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3241224727090263,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14480328117341879,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22103310574274282,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14386584430090266,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20886 : CornerProof.Search := (.branch (2,3) .done .done)
def c20973 : Cut := ⟨20973,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20973 : AnnotatedLeaf := [⟨⟨5992774934201203,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1059028945306923,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16580545542015763,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1344679587248832,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47080565029155213,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20973 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c20618,c20622,c20625,c20634,c20701,c20702,c20886,c20973]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20618,t20618,c20618.box),(f20622,t20622,c20622.box),(f20625,t20625,c20625.box),(f20634,t20634,c20634.box),(f20701,t20701,c20701.box),(f20702,t20702,c20702.box),(f20886,t20886,c20886.box),(f20973,t20973,c20973.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20618 : FifthStrict.CornerKernel.rawCheck f20618 t20618 c20618.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20618 : StrictCut c20618 := physical c20618 f20618 t20618 check20618
theorem check20622 : FifthStrict.CornerKernel.rawCheck f20622 t20622 c20622.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20622 : StrictCut c20622 := physical c20622 f20622 t20622 check20622
theorem check20625 : FifthStrict.CornerKernel.rawCheck f20625 t20625 c20625.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20625 : StrictCut c20625 := physical c20625 f20625 t20625 check20625
theorem check20634 : FifthStrict.CornerKernel.rawCheck f20634 t20634 c20634.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20634 : StrictCut c20634 := physical c20634 f20634 t20634 check20634
theorem check20701 : FifthStrict.CornerKernel.rawCheck f20701 t20701 c20701.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20701 : StrictCut c20701 := physical c20701 f20701 t20701 check20701
theorem check20702 : FifthStrict.CornerKernel.rawCheck f20702 t20702 c20702.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20702 : StrictCut c20702 := physical c20702 f20702 t20702 check20702
theorem check20886 : FifthStrict.CornerKernel.rawCheck f20886 t20886 c20886.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20886 : StrictCut c20886 := physical c20886 f20886 t20886 check20886
theorem check20973 : FifthStrict.CornerKernel.rawCheck f20973 t20973 c20973.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20973 : StrictCut c20973 := physical c20973 f20973 t20973 check20973
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20618
  · exact area20622
  · exact area20625
  · exact area20634
  · exact area20701
  · exact area20702
  · exact area20886
  · exact area20973
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0164
