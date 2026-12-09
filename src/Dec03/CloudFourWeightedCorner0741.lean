import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0741
def c17393 : Cut := ⟨17393,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1699810495857050,-1359848396685640),(-538180155470775,0)]⟩
def f17393 : AnnotatedLeaf := [⟨⟨19662174624057753,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨10217223746709141,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21268406202965388,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6305277707029861,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14604511757165791,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t17393 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)
def c17666 : Cut := ⟨17666,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f17666 : AnnotatedLeaf := [⟨⟨3066065614293393,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨17350894417366158,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6737338997743671,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨7481740061015651,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37421554947509060,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t17666 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,3) .done .done))))
def c17706 : Cut := ⟨17706,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f17706 : AnnotatedLeaf := [⟨⟨52169353143757166,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1713916463444315,[2, 7, 1, 11, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7564609680866188,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8599597043326950,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2010117706533315,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17706 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)
def c17745 : Cut := ⟨17745,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]⟩
def f17745 : AnnotatedLeaf := [⟨⟨15760011235950010,[6, 2, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10416356040120879,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15052124998876667,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨21392820297766889,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9436281465213488,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t17745 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)
def c17966 : Cut := ⟨17966,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17966 : AnnotatedLeaf := [⟨⟨7630775918073169,[0, 9, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25690833145556534,[0, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16921201941693473,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14103223489970856,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7711559542633902,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t17966 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))
def c17973 : Cut := ⟨17973,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17973 : AnnotatedLeaf := [⟨⟨2502545036784895,[0, 9, 8, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨7520292891438576,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20053451303189199,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27861926580421857,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14119378226093407,[0, 9, 5, 1, 3, 7, 12]⟩,(.rotate 2 .terminal)⟩]
def t17973 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)
def c18074 : Cut := ⟨18074,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-5423231068399849),(0,5439393586742556),(-1076360310941549,0)]⟩
def f18074 : AnnotatedLeaf := [⟨⟨7756338069367771,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14452063799858814,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23278481278913739,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22927081541242483,[0, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3643629348545126,[0, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18074 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)
def c18076 : Cut := ⟨18076,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5341797340225706),(0,5439393586742556),(-1076360310941549,0)]⟩
def f18076 : AnnotatedLeaf := [⟨⟨7756338069367771,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14452063799858814,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23278481278913739,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22927081541242483,[0, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3643629348545126,[0, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18076 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)
def cuts : List Cut := [c17393,c17666,c17706,c17745,c17966,c17973,c18074,c18076]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17393,t17393,c17393.box),(f17666,t17666,c17666.box),(f17706,t17706,c17706.box),(f17745,t17745,c17745.box),(f17966,t17966,c17966.box),(f17973,t17973,c17973.box),(f18074,t18074,c18074.box),(f18076,t18076,c18076.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17393 : FifthStrict.CornerKernel.rawCheck f17393 t17393 c17393.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17393 : StrictCut c17393 := physical c17393 f17393 t17393 check17393
theorem check17666 : FifthStrict.CornerKernel.rawCheck f17666 t17666 c17666.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17666 : StrictCut c17666 := physical c17666 f17666 t17666 check17666
theorem check17706 : FifthStrict.CornerKernel.rawCheck f17706 t17706 c17706.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17706 : StrictCut c17706 := physical c17706 f17706 t17706 check17706
theorem check17745 : FifthStrict.CornerKernel.rawCheck f17745 t17745 c17745.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17745 : StrictCut c17745 := physical c17745 f17745 t17745 check17745
theorem check17966 : FifthStrict.CornerKernel.rawCheck f17966 t17966 c17966.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17966 : StrictCut c17966 := physical c17966 f17966 t17966 check17966
theorem check17973 : FifthStrict.CornerKernel.rawCheck f17973 t17973 c17973.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17973 : StrictCut c17973 := physical c17973 f17973 t17973 check17973
theorem check18074 : FifthStrict.CornerKernel.rawCheck f18074 t18074 c18074.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18074 : StrictCut c18074 := physical c18074 f18074 t18074 check18074
theorem check18076 : FifthStrict.CornerKernel.rawCheck f18076 t18076 c18076.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18076 : StrictCut c18076 := physical c18076 f18076 t18076 check18076
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17393
  · exact area17666
  · exact area17706
  · exact area17745
  · exact area17966
  · exact area17973
  · exact area18074
  · exact area18076
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0741
