import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0258
def c4758 : Cut := ⟨4758,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4758 : AnnotatedLeaf := [⟨⟨18854369127380903,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41522099846167654,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11681125064379378,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4758 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done .done) .done)
def c4774 : Cut := ⟨4774,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4774 : AnnotatedLeaf := [⟨⟨31801577464060082,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨4812678066917231,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨35443338506950622,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4774 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c4806 : Cut := ⟨4806,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f4806 : AnnotatedLeaf := [⟨⟨9929735409443608,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨14666445676982443,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨47461412951501884,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4806 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c5035 : Cut := ⟨5035,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,10611356628042660),(13598483966856391,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f5035 : AnnotatedLeaf := [⟨⟨4191536490221115,[0, 6, 2, 7, 1, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨56610136419409910,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11255921128296909,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t5035 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c5083 : Cut := ⟨5083,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5083 : AnnotatedLeaf := [⟨⟨13460437888235536,[7, 0, 8, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨31079844319698303,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27517311829994096,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5083 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c5090 : Cut := ⟨5090,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5090 : AnnotatedLeaf := [⟨⟨11084706448197676,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6427379509994634,[7, 0, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54545508079735625,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5090 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c5309 : Cut := ⟨5309,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-9707506114493342),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5309 : AnnotatedLeaf := [⟨⟨9675203920065238,[6, 2, 1, 11, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨55000245325137696,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7382144792725001,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5309 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c5548 : Cut := ⟨5548,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f5548 : AnnotatedLeaf := [⟨⟨10936700726504524,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20839525795109104,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40281367516314307,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5548 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c4758,c4774,c4806,c5035,c5083,c5090,c5309,c5548]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4758,t4758,c4758.box),(f4774,t4774,c4774.box),(f4806,t4806,c4806.box),(f5035,t5035,c5035.box),(f5083,t5083,c5083.box),(f5090,t5090,c5090.box),(f5309,t5309,c5309.box),(f5548,t5548,c5548.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4758 : FifthStrict.CornerKernel.rawCheck f4758 t4758 c4758.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4758 : StrictCut c4758 := physical c4758 f4758 t4758 check4758
theorem check4774 : FifthStrict.CornerKernel.rawCheck f4774 t4774 c4774.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4774 : StrictCut c4774 := physical c4774 f4774 t4774 check4774
theorem check4806 : FifthStrict.CornerKernel.rawCheck f4806 t4806 c4806.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4806 : StrictCut c4806 := physical c4806 f4806 t4806 check4806
theorem check5035 : FifthStrict.CornerKernel.rawCheck f5035 t5035 c5035.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5035 : StrictCut c5035 := physical c5035 f5035 t5035 check5035
theorem check5083 : FifthStrict.CornerKernel.rawCheck f5083 t5083 c5083.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5083 : StrictCut c5083 := physical c5083 f5083 t5083 check5083
theorem check5090 : FifthStrict.CornerKernel.rawCheck f5090 t5090 c5090.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5090 : StrictCut c5090 := physical c5090 f5090 t5090 check5090
theorem check5309 : FifthStrict.CornerKernel.rawCheck f5309 t5309 c5309.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5309 : StrictCut c5309 := physical c5309 f5309 t5309 check5309
theorem check5548 : FifthStrict.CornerKernel.rawCheck f5548 t5548 c5548.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5548 : StrictCut c5548 := physical c5548 f5548 t5548 check5548
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4758
  · exact area4774
  · exact area4806
  · exact area5035
  · exact area5083
  · exact area5090
  · exact area5309
  · exact area5548
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0258
