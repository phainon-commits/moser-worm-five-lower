import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0684
def c28215 : Cut := ⟨28215,[(61310060517579817,66026219018932111),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f28215 : AnnotatedLeaf := [⟨⟨16504957790968869,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32130328779700676,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23422307467258390,[0, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t28215 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))
def c28240 : Cut := ⟨28240,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f28240 : AnnotatedLeaf := [⟨⟨25215445923085449,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20204279016437658,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26637869098404828,[2, 7, 1, 3, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t28240 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (2,3) (.branch (0,0) .done .done) .done)) .done)
def c28336 : Cut := ⟨28336,[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]⟩
def f28336 : AnnotatedLeaf := [⟨⟨29547114011864108,[0, 6, 2, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16106387550515529,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26404092475548298,[0, 6, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t28336 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c28460 : Cut := ⟨28460,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28460 : AnnotatedLeaf := [⟨⟨24159771690067527,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨35928516843241986,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11969305504618421,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28460 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done))
def c28660 : Cut := ⟨28660,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f28660 : AnnotatedLeaf := [⟨⟨37580846511276466,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27775977823238870,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6700769703412599,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t28660 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done))
def c28669 : Cut := ⟨28669,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-8159090380113836,-2719696793371279),(-8610882487532389,-1230211921123809),(-1359848396685640,0),(0,2152720621883097)]⟩
def f28669 : AnnotatedLeaf := [⟨⟨38028677935457879,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9052860782988540,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24976055319481516,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28669 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done)
def c28711 : Cut := ⟨28711,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]⟩
def f28711 : AnnotatedLeaf := [⟨⟨19677796834898189,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35726154979889482,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16653642223140263,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28711 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c28713 : Cut := ⟨28713,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-40205255169402),(0,2719696793371278),(0,2152720621883097)]⟩
def f28713 : AnnotatedLeaf := [⟨⟨19677796834898189,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35726154979889482,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16653642223140263,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t28713 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def cuts : List Cut := [c28215,c28240,c28336,c28460,c28660,c28669,c28711,c28713]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28215,t28215,c28215.box),(f28240,t28240,c28240.box),(f28336,t28336,c28336.box),(f28460,t28460,c28460.box),(f28660,t28660,c28660.box),(f28669,t28669,c28669.box),(f28711,t28711,c28711.box),(f28713,t28713,c28713.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28215 : FifthStrict.CornerKernel.rawCheck f28215 t28215 c28215.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28215 : StrictCut c28215 := physical c28215 f28215 t28215 check28215
theorem check28240 : FifthStrict.CornerKernel.rawCheck f28240 t28240 c28240.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28240 : StrictCut c28240 := physical c28240 f28240 t28240 check28240
theorem check28336 : FifthStrict.CornerKernel.rawCheck f28336 t28336 c28336.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28336 : StrictCut c28336 := physical c28336 f28336 t28336 check28336
theorem check28460 : FifthStrict.CornerKernel.rawCheck f28460 t28460 c28460.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28460 : StrictCut c28460 := physical c28460 f28460 t28460 check28460
theorem check28660 : FifthStrict.CornerKernel.rawCheck f28660 t28660 c28660.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28660 : StrictCut c28660 := physical c28660 f28660 t28660 check28660
theorem check28669 : FifthStrict.CornerKernel.rawCheck f28669 t28669 c28669.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28669 : StrictCut c28669 := physical c28669 f28669 t28669 check28669
theorem check28711 : FifthStrict.CornerKernel.rawCheck f28711 t28711 c28711.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28711 : StrictCut c28711 := physical c28711 f28711 t28711 check28711
theorem check28713 : FifthStrict.CornerKernel.rawCheck f28713 t28713 c28713.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28713 : StrictCut c28713 := physical c28713 f28713 t28713 check28713
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28215
  · exact area28240
  · exact area28336
  · exact area28460
  · exact area28660
  · exact area28669
  · exact area28711
  · exact area28713
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0684
