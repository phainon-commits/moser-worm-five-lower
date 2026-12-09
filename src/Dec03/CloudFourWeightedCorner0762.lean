import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0762
def c4039 : Cut := ⟨4039,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4039 : AnnotatedLeaf := [⟨⟨11793069635193843,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨128237297229598,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨112490983550054,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6645167174848402,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33701960245900105,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19676668701205931,[2, 7, 10, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩]
def t4039 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done))) .done)
def c4120 : Cut := ⟨4120,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4120 : AnnotatedLeaf := [⟨⟨3594425616733490,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8148629923302537,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5627246581477930,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5284902393355615,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30129225622296694,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨19273163900761668,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t4120 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done))
def c4432 : Cut := ⟨4432,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4432 : AnnotatedLeaf := [⟨⟨2655760880159198,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8943941757488598,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30178672954298728,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9532149626414253,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2718779785710771,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18028289033856386,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4432 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c4849 : Cut := ⟨4849,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4849 : AnnotatedLeaf := [⟨⟨722916082803255,[0, 9, 7, 2, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9420935296789918,[0, 7, 8, 10, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9227436877792049,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21186610796458362,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18769351758882472,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12730343225201878,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t4849 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))
def c5450 : Cut := ⟨5450,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5450 : AnnotatedLeaf := [⟨⟨8885052265359479,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16681160081554626,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1390372822182436,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20309157403407981,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6858299270608973,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17933552194814438,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5450 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done) .done)
def c6106 : Cut := ⟨6106,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6106 : AnnotatedLeaf := [⟨⟨8760770641812186,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4764124723305752,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11006051116734447,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12086454507219870,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29886237110964853,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5553955937890825,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6106 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done))
def c6256 : Cut := ⟨6256,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15885014460004011),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6256 : AnnotatedLeaf := [⟨⟨6007843179897939,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44783722547410,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨2858015302578722,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13269469110055462,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26532901451067282,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23344581271781118,[9, 7, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t6256 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) .done)
def c6400 : Cut := ⟨6400,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6400 : AnnotatedLeaf := [⟨⟨2594457380284033,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8854806018204464,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18883206936802852,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16430977123861256,[2, 7, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23049710979143162,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2244435599632165,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6400 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)))
def cuts : List Cut := [c4039,c4120,c4432,c4849,c5450,c6106,c6256,c6400]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4039,t4039,c4039.box),(f4120,t4120,c4120.box),(f4432,t4432,c4432.box),(f4849,t4849,c4849.box),(f5450,t5450,c5450.box),(f6106,t6106,c6106.box),(f6256,t6256,c6256.box),(f6400,t6400,c6400.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4039 : FifthStrict.CornerKernel.rawCheck f4039 t4039 c4039.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4039 : StrictCut c4039 := physical c4039 f4039 t4039 check4039
theorem check4120 : FifthStrict.CornerKernel.rawCheck f4120 t4120 c4120.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4120 : StrictCut c4120 := physical c4120 f4120 t4120 check4120
theorem check4432 : FifthStrict.CornerKernel.rawCheck f4432 t4432 c4432.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4432 : StrictCut c4432 := physical c4432 f4432 t4432 check4432
theorem check4849 : FifthStrict.CornerKernel.rawCheck f4849 t4849 c4849.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4849 : StrictCut c4849 := physical c4849 f4849 t4849 check4849
theorem check5450 : FifthStrict.CornerKernel.rawCheck f5450 t5450 c5450.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5450 : StrictCut c5450 := physical c5450 f5450 t5450 check5450
theorem check6106 : FifthStrict.CornerKernel.rawCheck f6106 t6106 c6106.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6106 : StrictCut c6106 := physical c6106 f6106 t6106 check6106
theorem check6256 : FifthStrict.CornerKernel.rawCheck f6256 t6256 c6256.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6256 : StrictCut c6256 := physical c6256 f6256 t6256 check6256
theorem check6400 : FifthStrict.CornerKernel.rawCheck f6400 t6400 c6400.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6400 : StrictCut c6400 := physical c6400 f6400 t6400 check6400
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4039
  · exact area4120
  · exact area4432
  · exact area4849
  · exact area5450
  · exact area6106
  · exact area6256
  · exact area6400
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0762
