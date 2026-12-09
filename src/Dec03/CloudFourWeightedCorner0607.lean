import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0607
def c10228 : Cut := ⟨10228,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10228 : AnnotatedLeaf := [⟨⟨10149541983967130,[2, 3, 1, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨5603939048283204,[2, 11, 5, 0]⟩,.terminal⟩,⟨⟨6680377037311125,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨26398061641619386,[0, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10734144307648117,[0, 6, 7, 8, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨12491530019098971,[0, 9, 6, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t10228 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c10301 : Cut := ⟨10301,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10301 : AnnotatedLeaf := [⟨⟨13515047253740776,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8382378561408487,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1688749267862659,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8079926826439856,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13899857864333403,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26491634264142752,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10301 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c10353 : Cut := ⟨10353,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10353 : AnnotatedLeaf := [⟨⟨12629103831417168,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨2180889739013263,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨19461435929867808,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6875927663463122,[6, 2, 7, 10, 1, 11, 3, 8, 4, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12304416635813220,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18605820238353352,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10353 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c10408 : Cut := ⟨10408,[(70742377520284405,71921417145622478),(344426950551884685,344648020481635574),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10408 : AnnotatedLeaf := [⟨⟨8516618103589639,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5732408797578760,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14403611985445787,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28693856046535446,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2203545074539917,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12507554030238384,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t10408 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)
def c10708 : Cut := ⟨10708,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10708 : AnnotatedLeaf := [⟨⟨10546354219192339,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6022921171408467,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12669426239605372,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2267950370467344,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5274330967849498,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35276611069404912,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t10708 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c10818 : Cut := ⟨10818,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10818 : AnnotatedLeaf := [⟨⟨3966080960612989,[0, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3148061247585844,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17041608812236564,[0, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2840795705047509,[0, 9, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33890239317189025,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11170807995256002,[0, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t10818 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c10837 : Cut := ⟨10837,[(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10837 : AnnotatedLeaf := [⟨⟨7671093294858894,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2828646074116774,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5506849294594846,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18954652329521834,[0, 9, 6, 7, 1, 3, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21087702669384457,[0, 9, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16008650375451128,[0, 9, 6, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10837 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) .done (.branch (1,0) .done .done)))
def c10864 : Cut := ⟨10864,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10864 : AnnotatedLeaf := [⟨⟨3966080960612989,[0, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3148061247585844,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17041608812236564,[0, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2840795705047509,[0, 9, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33890239317189025,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11170807995256002,[0, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t10864 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def cuts : List Cut := [c10228,c10301,c10353,c10408,c10708,c10818,c10837,c10864]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10228,t10228,c10228.box),(f10301,t10301,c10301.box),(f10353,t10353,c10353.box),(f10408,t10408,c10408.box),(f10708,t10708,c10708.box),(f10818,t10818,c10818.box),(f10837,t10837,c10837.box),(f10864,t10864,c10864.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10228 : FifthStrict.CornerKernel.rawCheck f10228 t10228 c10228.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10228 : StrictCut c10228 := physical c10228 f10228 t10228 check10228
theorem check10301 : FifthStrict.CornerKernel.rawCheck f10301 t10301 c10301.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10301 : StrictCut c10301 := physical c10301 f10301 t10301 check10301
theorem check10353 : FifthStrict.CornerKernel.rawCheck f10353 t10353 c10353.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10353 : StrictCut c10353 := physical c10353 f10353 t10353 check10353
theorem check10408 : FifthStrict.CornerKernel.rawCheck f10408 t10408 c10408.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10408 : StrictCut c10408 := physical c10408 f10408 t10408 check10408
theorem check10708 : FifthStrict.CornerKernel.rawCheck f10708 t10708 c10708.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10708 : StrictCut c10708 := physical c10708 f10708 t10708 check10708
theorem check10818 : FifthStrict.CornerKernel.rawCheck f10818 t10818 c10818.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10818 : StrictCut c10818 := physical c10818 f10818 t10818 check10818
theorem check10837 : FifthStrict.CornerKernel.rawCheck f10837 t10837 c10837.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10837 : StrictCut c10837 := physical c10837 f10837 t10837 check10837
theorem check10864 : FifthStrict.CornerKernel.rawCheck f10864 t10864 c10864.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10864 : StrictCut c10864 := physical c10864 f10864 t10864 check10864
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10228
  · exact area10301
  · exact area10353
  · exact area10408
  · exact area10708
  · exact area10818
  · exact area10837
  · exact area10864
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0607
