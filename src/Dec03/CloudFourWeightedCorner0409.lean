import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0409
def c4569 : Cut := ⟨4569,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4569 : AnnotatedLeaf := [⟨⟨1188598876739687,[6, 2, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8804464565396935,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4573418968422417,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8313174664267244,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32206889108674846,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16971047854426804,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4569 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
theorem check4569 : FifthStrict.CornerKernel.rawCheck f4569 t4569 c4569.box = true := by decide +kernel
theorem area4569 : StrictCut c4569 := physical c4569 f4569 t4569 check4569
def c4572 : Cut := ⟨4572,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4572 : AnnotatedLeaf := [⟨⟨5516569071397028,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6263353079303842,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11992423958686392,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8213485937277126,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26299103722748001,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13772658268515545,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4572 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
theorem check4572 : FifthStrict.CornerKernel.rawCheck f4572 t4572 c4572.box = true := by decide +kernel
theorem area4572 : StrictCut c4572 := physical c4572 f4572 t4572 check4572
def c4828 : Cut := ⟨4828,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4828 : AnnotatedLeaf := [⟨⟨1861817127027177,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4984029805544355,[0, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12813187205362125,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨29844665385426781,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10909175457067151,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11644719057500345,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t4828 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done .done))
theorem check4828 : FifthStrict.CornerKernel.rawCheck f4828 t4828 c4828.box = true := by decide +kernel
theorem area4828 : StrictCut c4828 := physical c4828 f4828 t4828 check4828
def c4908 : Cut := ⟨4908,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4908 : AnnotatedLeaf := [⟨⟨4076251469385989,[2, 7, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15591545913519759,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26813250842354024,[2, 7, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨777809845393914,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15636871293045795,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9161864674228452,[2, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4908 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
theorem check4908 : FifthStrict.CornerKernel.rawCheck f4908 t4908 c4908.box = true := by decide +kernel
theorem area4908 : StrictCut c4908 := physical c4908 f4908 t4908 check4908
def c4995 : Cut := ⟨4995,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f4995 : AnnotatedLeaf := [⟨⟨3115188425955365,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6178943294259395,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨22437212616357089,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11305952073625777,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨18382256399773427,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨10638041227956879,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4995 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
theorem check4995 : FifthStrict.CornerKernel.rawCheck f4995 t4995 c4995.box = true := by decide +kernel
theorem area4995 : StrictCut c4995 := physical c4995 f4995 t4995 check4995
def c5331 : Cut := ⟨5331,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5331 : AnnotatedLeaf := [⟨⟨207864397198158,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨3965870476414934,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3977828578248758,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31719363248365551,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13294288785105723,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18892378552594809,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5331 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done .done))
theorem check5331 : FifthStrict.CornerKernel.rawCheck f5331 t5331 c5331.box = true := by decide +kernel
theorem area5331 : StrictCut c5331 := physical c5331 f5331 t5331 check5331
def c5570 : Cut := ⟨5570,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5570 : AnnotatedLeaf := [⟨⟨10132663933715626,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2693560495207405,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12313118082392041,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18937099315786976,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13719182598597741,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14261969612228143,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5570 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
theorem check5570 : FifthStrict.CornerKernel.rawCheck f5570 t5570 c5570.box = true := by decide +kernel
theorem area5570 : StrictCut c5570 := physical c5570 f5570 t5570 check5570
def c5796 : Cut := ⟨5796,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f5796 : AnnotatedLeaf := [⟨⟨5873530070412342,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21795296209218705,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29628005464132635,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3436635122288334,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9261654002781711,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2062473169094204,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5796 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
theorem check5796 : FifthStrict.CornerKernel.rawCheck f5796 t5796 c5796.box = true := by decide +kernel
theorem area5796 : StrictCut c5796 := physical c5796 f5796 t5796 check5796
def cuts : List Cut := [c4569,c4572,c4828,c4908,c4995,c5331,c5570,c5796]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4569
  · exact area4572
  · exact area4828
  · exact area4908
  · exact area4995
  · exact area5331
  · exact area5570
  · exact area5796
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0409
