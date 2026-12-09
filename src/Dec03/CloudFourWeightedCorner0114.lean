import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0114
def c20594 : Cut := ⟨20594,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-5804113098965529,0)]⟩
def f20594 : AnnotatedLeaf := [⟨⟨2077269475453952,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4909560222677165,[4, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6188706095624161,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨58882058244172655,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20594 : CornerProof.Search := (.branch (0,0) .done .done)
def c20638 : Cut := ⟨20638,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f20638 : AnnotatedLeaf := [⟨⟨42941700525528567,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7242121178953806,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13829658275357743,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8044114058087818,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t20638 : CornerProof.Search := (.branch (0,1) .done .done)
def c20794 : Cut := ⟨20794,[(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20794 : AnnotatedLeaf := [⟨⟨14412380328179904,[9, 6, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7004831414504049,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24869042154230225,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25771340141013755,[9, 6, 10, 1, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20794 : CornerProof.Search := (.branch (2,3) .done .done)
def c20829 : Cut := ⟨20829,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,0)]⟩
def f20829 : AnnotatedLeaf := [⟨⟨8030192963265255,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37842632649584134,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19103452486189253,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7081315938889292,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20829 : CornerProof.Search := (.branch (0,1) .done .done)
def c20926 : Cut := ⟨20926,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f20926 : AnnotatedLeaf := [⟨⟨22538003846973200,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21363717553964483,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5879147464270757,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨22276725172719494,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩]
def t20926 : CornerProof.Search := (.branch (1,3) .done .done)
def c20964 : Cut := ⟨20964,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20964 : AnnotatedLeaf := [⟨⟨43085074961537713,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨59246978797082,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12698417027299464,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16214855070293675,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20964 : CornerProof.Search := (.branch (1,1) .done .done)
def c20979 : Cut := ⟨20979,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-8610882487532389,-634369837752004),(-10878787173485114,0),(0,4305441243766194)]⟩
def f20979 : AnnotatedLeaf := [⟨⟨7366550297029544,[2, 7, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15630529360085671,[4, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27161440702444476,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21899073678368243,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t20979 : CornerProof.Search := (.branch (1,3) .done .done)
def c20991 : Cut := ⟨20991,[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20991 : AnnotatedLeaf := [⟨⟨4440624388657890,[0, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨19106931931232563,[0, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11293537354112529,[0, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37216500363924952,[0, 5, 10, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20991 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c20594,c20638,c20794,c20829,c20926,c20964,c20979,c20991]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20594,t20594,c20594.box),(f20638,t20638,c20638.box),(f20794,t20794,c20794.box),(f20829,t20829,c20829.box),(f20926,t20926,c20926.box),(f20964,t20964,c20964.box),(f20979,t20979,c20979.box),(f20991,t20991,c20991.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20594 : FifthStrict.CornerKernel.rawCheck f20594 t20594 c20594.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20594 : StrictCut c20594 := physical c20594 f20594 t20594 check20594
theorem check20638 : FifthStrict.CornerKernel.rawCheck f20638 t20638 c20638.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20638 : StrictCut c20638 := physical c20638 f20638 t20638 check20638
theorem check20794 : FifthStrict.CornerKernel.rawCheck f20794 t20794 c20794.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20794 : StrictCut c20794 := physical c20794 f20794 t20794 check20794
theorem check20829 : FifthStrict.CornerKernel.rawCheck f20829 t20829 c20829.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20829 : StrictCut c20829 := physical c20829 f20829 t20829 check20829
theorem check20926 : FifthStrict.CornerKernel.rawCheck f20926 t20926 c20926.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20926 : StrictCut c20926 := physical c20926 f20926 t20926 check20926
theorem check20964 : FifthStrict.CornerKernel.rawCheck f20964 t20964 c20964.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20964 : StrictCut c20964 := physical c20964 f20964 t20964 check20964
theorem check20979 : FifthStrict.CornerKernel.rawCheck f20979 t20979 c20979.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20979 : StrictCut c20979 := physical c20979 f20979 t20979 check20979
theorem check20991 : FifthStrict.CornerKernel.rawCheck f20991 t20991 c20991.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20991 : StrictCut c20991 := physical c20991 f20991 t20991 check20991
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20594
  · exact area20638
  · exact area20794
  · exact area20829
  · exact area20926
  · exact area20964
  · exact area20979
  · exact area20991
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0114
