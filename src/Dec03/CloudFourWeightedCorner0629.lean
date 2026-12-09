import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0629
def c31676 : Cut := ⟨31676,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f31676 : AnnotatedLeaf := [⟨⟨7657037884681044,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7281247299594897,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18573018017674398,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3939650883638224,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14714234201290803,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19892405751048568,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31676 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c31843 : Cut := ⟨31843,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31843 : AnnotatedLeaf := [⟨⟨4976219472966334,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11388153287151817,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨121352266055516,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15785155445134025,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨23014172655152641,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16772540911467600,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31843 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c31996 : Cut := ⟨31996,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31996 : AnnotatedLeaf := [⟨⟨19314269443510980,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨691599780376777,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12751804570779758,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16840206035460704,[0, 6, 2, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨16927622849783005,[0, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5532091358016708,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31996 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c32163 : Cut := ⟨32163,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-11900979629260531,-8610882487532389),(5439393586742556,10722164228236154),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f32163 : AnnotatedLeaf := [⟨⟨1566318225879130,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21429685395185392,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨25367457949582057,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5139318882546729,[0, 8, 2, 5, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12609172891840783,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨5945640692893842,[0, 8, 5, 10, 1, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t32163 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c33172 : Cut := ⟨33172,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33172 : AnnotatedLeaf := [⟨⟨7013317500252026,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19046329928425927,[0, 2, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8996918590623737,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19983687466468374,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5088544589999677,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11928795962158193,[0, 9, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t33172 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
def c33226 : Cut := ⟨33226,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33226 : AnnotatedLeaf := [⟨⟨4738002692545499,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18745594081897791,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨972732555573347,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18494872926034552,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26928243548267138,[2, 7, 10, 1, 3, 4, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2178148233609607,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33226 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)
def c34454 : Cut := ⟨34454,[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-3229080932824647,-2152720621883098)]⟩
def f34454 : AnnotatedLeaf := [⟨⟨6861120109242776,[0, 7, 8, 10, 3, 4]⟩,.terminal⟩,⟨⟨8296940088330498,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9164748428303714,[0, 2, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4143264243283979,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18373213478334300,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨25218307690432665,[0, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34454 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c2690 : Cut := ⟨2690,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2690 : AnnotatedLeaf := [⟨⟨6281771216512719,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8642822016089699,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11506942620212098,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12694707790588767,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14973329746617941,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10949651854053743,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7008368793852965,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2690 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done .done) (.branch (1,3) .done .done))
def cuts : List Cut := [c31676,c31843,c31996,c32163,c33172,c33226,c34454,c2690]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31676,t31676,c31676.box),(f31843,t31843,c31843.box),(f31996,t31996,c31996.box),(f32163,t32163,c32163.box),(f33172,t33172,c33172.box),(f33226,t33226,c33226.box),(f34454,t34454,c34454.box),(f2690,t2690,c2690.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31676 : FifthStrict.CornerKernel.rawCheck f31676 t31676 c31676.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31676 : StrictCut c31676 := physical c31676 f31676 t31676 check31676
theorem check31843 : FifthStrict.CornerKernel.rawCheck f31843 t31843 c31843.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31843 : StrictCut c31843 := physical c31843 f31843 t31843 check31843
theorem check31996 : FifthStrict.CornerKernel.rawCheck f31996 t31996 c31996.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31996 : StrictCut c31996 := physical c31996 f31996 t31996 check31996
theorem check32163 : FifthStrict.CornerKernel.rawCheck f32163 t32163 c32163.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32163 : StrictCut c32163 := physical c32163 f32163 t32163 check32163
theorem check33172 : FifthStrict.CornerKernel.rawCheck f33172 t33172 c33172.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33172 : StrictCut c33172 := physical c33172 f33172 t33172 check33172
theorem check33226 : FifthStrict.CornerKernel.rawCheck f33226 t33226 c33226.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33226 : StrictCut c33226 := physical c33226 f33226 t33226 check33226
theorem check34454 : FifthStrict.CornerKernel.rawCheck f34454 t34454 c34454.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34454 : StrictCut c34454 := physical c34454 f34454 t34454 check34454
theorem check2690 : FifthStrict.CornerKernel.rawCheck f2690 t2690 c2690.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2690 : StrictCut c2690 := physical c2690 f2690 t2690 check2690
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31676
  · exact area31843
  · exact area31996
  · exact area32163
  · exact area33172
  · exact area33226
  · exact area34454
  · exact area2690
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0629
