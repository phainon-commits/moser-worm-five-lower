import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0181
def c31700 : Cut := ⟨31700,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-679924198342820),(-3229080932824647,-2152720621883098)]⟩
def f31700 : AnnotatedLeaf := [⟨⟨19529820512703405,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6678273820256346,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4044501096089278,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2395910318017491,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨39409088290861414,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31700 : CornerProof.Search := (.branch (2,0) .done .done)
def c31709 : Cut := ⟨31709,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31709 : AnnotatedLeaf := [⟨⟨4352488219021821,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9437362761468540,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21108544875005819,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22569686035292516,[0, 9, 6, 2, 10, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14589512147139238,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31709 : CornerProof.Search := (.branch (1,0) .done .done)
def c31759 : Cut := ⟨31759,[(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(0,7074237752028440),(-3399620991714099,-2719696793371279),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f31759 : AnnotatedLeaf := [⟨⟨5922087161018711,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23844119436216711,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8278320550146286,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13633003157280260,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20380063733265965,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31759 : CornerProof.Search := (.branch (0,3) .done .done)
def c31827 : Cut := ⟨31827,[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f31827 : AnnotatedLeaf := [⟨⟨979573344242911,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3773645683131202,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨30832075857720283,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1162157704057598,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35310141448775940,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31827 : CornerProof.Search := (.branch (0,3) .done .done)
def c31879 : Cut := ⟨31879,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-9687242798473938,-9149062643003164),(-1359848396685640,-679924198342820),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31879 : AnnotatedLeaf := [⟨⟨2920332087633371,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17570019776965666,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10024902892720719,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4909778417981690,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36632560862626487,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31879 : CornerProof.Search := (.branch (2,0) .done .done)
def c31924 : Cut := ⟨31924,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31924 : AnnotatedLeaf := [⟨⟨19529070124448164,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7386618207607087,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨8102546433886849,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24273356964513998,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12766002307471836,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31924 : CornerProof.Search := (.branch (2,0) .done .done)
def c32027 : Cut := ⟨32027,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f32027 : AnnotatedLeaf := [⟨⟨13220188961252050,[0, 2, 7, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10657593212703577,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨28241735485481266,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3194227110128291,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16743849268362750,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32027 : CornerProof.Search := (.branch (1,0) .done .done)
def c32059 : Cut := ⟨32059,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]⟩
def f32059 : AnnotatedLeaf := [⟨⟨14846096730922546,[0, 6, 2, 7, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4426957301281268,[0, 9, 6, 2, 7, 10, 3, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24925244148143698,[0, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5262955673087251,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22596340184493171,[0, 9, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t32059 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c31700,c31709,c31759,c31827,c31879,c31924,c32027,c32059]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31700,t31700,c31700.box),(f31709,t31709,c31709.box),(f31759,t31759,c31759.box),(f31827,t31827,c31827.box),(f31879,t31879,c31879.box),(f31924,t31924,c31924.box),(f32027,t32027,c32027.box),(f32059,t32059,c32059.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31700 : FifthStrict.CornerKernel.rawCheck f31700 t31700 c31700.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31700 : StrictCut c31700 := physical c31700 f31700 t31700 check31700
theorem check31709 : FifthStrict.CornerKernel.rawCheck f31709 t31709 c31709.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31709 : StrictCut c31709 := physical c31709 f31709 t31709 check31709
theorem check31759 : FifthStrict.CornerKernel.rawCheck f31759 t31759 c31759.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31759 : StrictCut c31759 := physical c31759 f31759 t31759 check31759
theorem check31827 : FifthStrict.CornerKernel.rawCheck f31827 t31827 c31827.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31827 : StrictCut c31827 := physical c31827 f31827 t31827 check31827
theorem check31879 : FifthStrict.CornerKernel.rawCheck f31879 t31879 c31879.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31879 : StrictCut c31879 := physical c31879 f31879 t31879 check31879
theorem check31924 : FifthStrict.CornerKernel.rawCheck f31924 t31924 c31924.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31924 : StrictCut c31924 := physical c31924 f31924 t31924 check31924
theorem check32027 : FifthStrict.CornerKernel.rawCheck f32027 t32027 c32027.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32027 : StrictCut c32027 := physical c32027 f32027 t32027 check32027
theorem check32059 : FifthStrict.CornerKernel.rawCheck f32059 t32059 c32059.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32059 : StrictCut c32059 := physical c32059 f32059 t32059 check32059
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31700
  · exact area31709
  · exact area31759
  · exact area31827
  · exact area31879
  · exact area31924
  · exact area32027
  · exact area32059
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0181
