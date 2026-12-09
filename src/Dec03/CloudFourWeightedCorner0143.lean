import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0143
def c4424 : Cut := ⟨4424,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4424 : AnnotatedLeaf := [⟨⟨11395852807973964,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4764339315585137,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16515933259920689,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6866168471147242,[0, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32515300183300902,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4424 : CornerProof.Search := (.branch (2,0) .done .done)
def c4464 : Cut := ⟨4464,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4464 : AnnotatedLeaf := [⟨⟨3038327403756463,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨12654213152121709,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6848173016918823,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33259572591252224,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16257307873878715,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4464 : CornerProof.Search := (.branch (1,3) .done .done)
def c4473 : Cut := ⟨4473,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4473 : AnnotatedLeaf := [⟨⟨5027822736307104,[0, 9, 6, 2, 1, 11, 3, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4114828447293996,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13281742287523059,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7792716505382062,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41840484061421713,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4473 : CornerProof.Search := (.branch (2,0) .done .done)
def c4821 : Cut := ⟨4821,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4821 : AnnotatedLeaf := [⟨⟨4485222779163003,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12054920590859397,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7864298295333841,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12139902579079156,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35513249793492536,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4821 : CornerProof.Search := (.branch (1,3) .done .done)
def c4831 : Cut := ⟨4831,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4831 : AnnotatedLeaf := [⟨⟨4485222779163003,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12054920590859397,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7864298295333841,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12139902579079156,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35513249793492536,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4831 : CornerProof.Search := (.branch (1,3) .done .done)
def c4887 : Cut := ⟨4887,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4887 : AnnotatedLeaf := [⟨⟨8416043572696588,[0, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8016169970988551,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9687584846185250,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40102199655343719,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5835595992713826,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t4887 : CornerProof.Search := (.branch (2,1) .done .done)
def c5028 : Cut := ⟨5028,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5028 : AnnotatedLeaf := [⟨⟨9822490939315455,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1656795688074510,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨875663914760042,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨24732142885678922,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34970500610099005,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5028 : CornerProof.Search := (.branch (1,0) .done .done)
def c5100 : Cut := ⟨5100,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5100 : AnnotatedLeaf := [⟨⟨6297859515533567,[9, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2296680093498236,[9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24330022311616127,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3045271882324274,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨36087760234955729,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5100 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c4424,c4464,c4473,c4821,c4831,c4887,c5028,c5100]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4424,t4424,c4424.box),(f4464,t4464,c4464.box),(f4473,t4473,c4473.box),(f4821,t4821,c4821.box),(f4831,t4831,c4831.box),(f4887,t4887,c4887.box),(f5028,t5028,c5028.box),(f5100,t5100,c5100.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4424 : FifthStrict.CornerKernel.rawCheck f4424 t4424 c4424.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4424 : StrictCut c4424 := physical c4424 f4424 t4424 check4424
theorem check4464 : FifthStrict.CornerKernel.rawCheck f4464 t4464 c4464.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4464 : StrictCut c4464 := physical c4464 f4464 t4464 check4464
theorem check4473 : FifthStrict.CornerKernel.rawCheck f4473 t4473 c4473.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4473 : StrictCut c4473 := physical c4473 f4473 t4473 check4473
theorem check4821 : FifthStrict.CornerKernel.rawCheck f4821 t4821 c4821.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4821 : StrictCut c4821 := physical c4821 f4821 t4821 check4821
theorem check4831 : FifthStrict.CornerKernel.rawCheck f4831 t4831 c4831.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4831 : StrictCut c4831 := physical c4831 f4831 t4831 check4831
theorem check4887 : FifthStrict.CornerKernel.rawCheck f4887 t4887 c4887.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4887 : StrictCut c4887 := physical c4887 f4887 t4887 check4887
theorem check5028 : FifthStrict.CornerKernel.rawCheck f5028 t5028 c5028.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5028 : StrictCut c5028 := physical c5028 f5028 t5028 check5028
theorem check5100 : FifthStrict.CornerKernel.rawCheck f5100 t5100 c5100.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5100 : StrictCut c5100 := physical c5100 f5100 t5100 check5100
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4424
  · exact area4464
  · exact area4473
  · exact area4821
  · exact area4831
  · exact area4887
  · exact area5028
  · exact area5100
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0143
