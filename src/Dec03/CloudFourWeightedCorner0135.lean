import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0135
def c31478 : Cut := ⟨31478,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f31478 : AnnotatedLeaf := [⟨⟨11469042703648751,[9, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4154911921014646,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18479785074649326,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37953854338615211,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31478 : CornerProof.Search := (.branch (1,3) .done .done)
def c31514 : Cut := ⟨31514,[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-21757574346970227,-13598483966856393),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31514 : AnnotatedLeaf := [⟨⟨5406199967818608,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨42364632687995374,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨12848862547069145,[2, 10, 1, 5, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11437898835044806,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31514 : CornerProof.Search := (.branch (1,3) .done .done)
def c31765 : Cut := ⟨31765,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31765 : AnnotatedLeaf := [⟨⟨1511281357695219,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨17024446134488610,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4415621628505828,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49106244917238277,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31765 : CornerProof.Search := (.branch (1,0) .done .done)
def c31939 : Cut := ⟨31939,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31939 : AnnotatedLeaf := [⟨⟨27633465528566410,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13099227522245055,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4817799560413476,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26507101426702993,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31939 : CornerProof.Search := (.branch (0,0) .done .done)
def c31941 : Cut := ⟨31941,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31941 : AnnotatedLeaf := [⟨⟨14799727726370637,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6118866074042750,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29653934452598461,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21485065784916086,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31941 : CornerProof.Search := (.branch (1,0) .done .done)
def c31963 : Cut := ⟨31963,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-1076360310941549,0)]⟩
def f31963 : AnnotatedLeaf := [⟨⟨18231625133908572,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22289306212465734,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22074484149952191,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9462178541601437,[0, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31963 : CornerProof.Search := (.branch (2,3) .done .done)
def c32066 : Cut := ⟨32066,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-12101158507801656,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389),(9518938776799473,10878787173485113),(-4305441243766195,0)]⟩
def f32066 : AnnotatedLeaf := [⟨⟨18015727035343261,[0, 6, 2, 10, 11, 1, 5]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨11821711808247979,[0, 6, 2, 10, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34078775057627908,[2, 7, 10, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8141380136708787,[0, 6, 2, 10, 11, 3, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t32066 : CornerProof.Search := (.branch (1,3) .done .done)
def c32176 : Cut := ⟨32176,[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f32176 : AnnotatedLeaf := [⟨⟨26164402328765639,[0, 9, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13476918540839440,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4276169283063997,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28140103885258858,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32176 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c31478,c31514,c31765,c31939,c31941,c31963,c32066,c32176]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31478,t31478,c31478.box),(f31514,t31514,c31514.box),(f31765,t31765,c31765.box),(f31939,t31939,c31939.box),(f31941,t31941,c31941.box),(f31963,t31963,c31963.box),(f32066,t32066,c32066.box),(f32176,t32176,c32176.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31478 : FifthStrict.CornerKernel.rawCheck f31478 t31478 c31478.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31478 : StrictCut c31478 := physical c31478 f31478 t31478 check31478
theorem check31514 : FifthStrict.CornerKernel.rawCheck f31514 t31514 c31514.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31514 : StrictCut c31514 := physical c31514 f31514 t31514 check31514
theorem check31765 : FifthStrict.CornerKernel.rawCheck f31765 t31765 c31765.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31765 : StrictCut c31765 := physical c31765 f31765 t31765 check31765
theorem check31939 : FifthStrict.CornerKernel.rawCheck f31939 t31939 c31939.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31939 : StrictCut c31939 := physical c31939 f31939 t31939 check31939
theorem check31941 : FifthStrict.CornerKernel.rawCheck f31941 t31941 c31941.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31941 : StrictCut c31941 := physical c31941 f31941 t31941 check31941
theorem check31963 : FifthStrict.CornerKernel.rawCheck f31963 t31963 c31963.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31963 : StrictCut c31963 := physical c31963 f31963 t31963 check31963
theorem check32066 : FifthStrict.CornerKernel.rawCheck f32066 t32066 c32066.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32066 : StrictCut c32066 := physical c32066 f32066 t32066 check32066
theorem check32176 : FifthStrict.CornerKernel.rawCheck f32176 t32176 c32176.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32176 : StrictCut c32176 := physical c32176 f32176 t32176 check32176
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31478
  · exact area31514
  · exact area31765
  · exact area31939
  · exact area31941
  · exact area31963
  · exact area32066
  · exact area32176
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0135
