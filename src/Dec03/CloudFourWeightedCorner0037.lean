import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0037
def c4420 : Cut := ⟨4420,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4420 : AnnotatedLeaf := [⟨⟨38302595007302678,[2, 7, 1, 8, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨9033769483736161,[2, 7, 1, 8, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨24721229546889095,[2, 7, 1, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t4420 : CornerProof.Search := (.branch (0,0) .done .done)
def c4466 : Cut := ⟨4466,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4466 : AnnotatedLeaf := [⟨⟨9763878787921846,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2372055219165671,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨59921660030840418,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4466 : CornerProof.Search := (.branch (2,1) .done .done)
def c4560 : Cut := ⟨4560,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4560 : AnnotatedLeaf := [⟨⟨12899309059848782,[12, 0, 9, 6, 2, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨13473282672236393,[6, 2, 7, 1, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45685002305842760,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t4560 : CornerProof.Search := (.branch (2,3) .done .done)
def c4750 : Cut := ⟨4750,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4750 : AnnotatedLeaf := [⟨⟨3675677039194718,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19883694348217352,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨48498222650515865,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4750 : CornerProof.Search := (.branch (2,0) .done .done)
def c4785 : Cut := ⟨4785,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4785 : AnnotatedLeaf := [⟨⟨5381447031345076,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12681824397177944,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨53994322609404915,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4785 : CornerProof.Search := (.branch (2,3) .done .done)
def c4820 : Cut := ⟨4820,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4820 : AnnotatedLeaf := [⟨⟨52670545992093083,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19087169055203751,[0, 8, 3, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨299878990631101,[8, 10, 3, 1, 6, 12, 0, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t4820 : CornerProof.Search := (.branch (2,1) .done .done)
def c4896 : Cut := ⟨4896,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4896 : AnnotatedLeaf := [⟨⟨29280722664687743,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37770592349368776,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5006279023871416,[0, 6, 2, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4896 : CornerProof.Search := (.branch (2,3) .done .done)
def c5084 : Cut := ⟨5084,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5084 : AnnotatedLeaf := [⟨⟨7714760340961067,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3193835041564903,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨61148998655401965,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5084 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c4420,c4466,c4560,c4750,c4785,c4820,c4896,c5084]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4420,t4420,c4420.box),(f4466,t4466,c4466.box),(f4560,t4560,c4560.box),(f4750,t4750,c4750.box),(f4785,t4785,c4785.box),(f4820,t4820,c4820.box),(f4896,t4896,c4896.box),(f5084,t5084,c5084.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4420 : FifthStrict.CornerKernel.rawCheck f4420 t4420 c4420.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4420 : StrictCut c4420 := physical c4420 f4420 t4420 check4420
theorem check4466 : FifthStrict.CornerKernel.rawCheck f4466 t4466 c4466.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4466 : StrictCut c4466 := physical c4466 f4466 t4466 check4466
theorem check4560 : FifthStrict.CornerKernel.rawCheck f4560 t4560 c4560.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4560 : StrictCut c4560 := physical c4560 f4560 t4560 check4560
theorem check4750 : FifthStrict.CornerKernel.rawCheck f4750 t4750 c4750.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4750 : StrictCut c4750 := physical c4750 f4750 t4750 check4750
theorem check4785 : FifthStrict.CornerKernel.rawCheck f4785 t4785 c4785.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4785 : StrictCut c4785 := physical c4785 f4785 t4785 check4785
theorem check4820 : FifthStrict.CornerKernel.rawCheck f4820 t4820 c4820.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4820 : StrictCut c4820 := physical c4820 f4820 t4820 check4820
theorem check4896 : FifthStrict.CornerKernel.rawCheck f4896 t4896 c4896.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4896 : StrictCut c4896 := physical c4896 f4896 t4896 check4896
theorem check5084 : FifthStrict.CornerKernel.rawCheck f5084 t5084 c5084.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5084 : StrictCut c5084 := physical c5084 f5084 t5084 check5084
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4420
  · exact area4466
  · exact area4560
  · exact area4750
  · exact area4785
  · exact area4820
  · exact area4896
  · exact area5084
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0037
