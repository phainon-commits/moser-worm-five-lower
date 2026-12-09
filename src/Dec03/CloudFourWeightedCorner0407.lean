import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0407
def c2772 : Cut := ⟨2772,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f2772 : AnnotatedLeaf := [⟨⟨475860352633537,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨790371358309980,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨173375182941273,[2, 7, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨47479253763267328,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12450767326382092,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨10687966054393723,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t2772 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c2804 : Cut := ⟨2804,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-8159090380113836,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]⟩
def f2804 : AnnotatedLeaf := [⟨⟨20844948777578804,[9, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30631226380376965,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11451218537187529,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1691043437541638,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3907390338499473,[9, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3531766566743523,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2804 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c2816 : Cut := ⟨2816,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,-35419910349343)]⟩
def f2816 : AnnotatedLeaf := [⟨⟨12818175464371983,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1225259331853247,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4108536882579471,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10206014107081421,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22217263340394253,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21482344911647558,[0, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t2816 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done .done) .done)
def c2864 : Cut := ⟨2864,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,7074237752028440),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,0)]⟩
def f2864 : AnnotatedLeaf := [⟨⟨24764874950948181,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13781170418318075,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13761940624389185,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3559697960130371,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1079890987854327,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15110019096287793,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t2864 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c3235 : Cut := ⟨3235,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3235 : AnnotatedLeaf := [⟨⟨4407009881327167,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2702846197063102,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18672153774687869,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24225066606847401,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9178668586377555,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12871848991624838,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3235 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c3236 : Cut := ⟨3236,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3236 : AnnotatedLeaf := [⟨⟨4407009881327167,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2702846197063102,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18672153774687869,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24225066606847401,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9178668586377555,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12871848991624838,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3236 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c3243 : Cut := ⟨3243,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3243 : AnnotatedLeaf := [⟨⟨17152959213283551,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨766635299370146,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨695264125901652,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨116992781854566,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35485898783894271,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17839843833623747,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t3243 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c3250 : Cut := ⟨3250,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3250 : AnnotatedLeaf := [⟨⟨17152959213283551,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨766635299370146,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨695264125901652,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨116992781854566,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35485898783894271,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17839843833623747,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t3250 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c2772,c2804,c2816,c2864,c3235,c3236,c3243,c3250]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2772,t2772,c2772.box),(f2804,t2804,c2804.box),(f2816,t2816,c2816.box),(f2864,t2864,c2864.box),(f3235,t3235,c3235.box),(f3236,t3236,c3236.box),(f3243,t3243,c3243.box),(f3250,t3250,c3250.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2772 : FifthStrict.CornerKernel.rawCheck f2772 t2772 c2772.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2772 : StrictCut c2772 := physical c2772 f2772 t2772 check2772
theorem check2804 : FifthStrict.CornerKernel.rawCheck f2804 t2804 c2804.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2804 : StrictCut c2804 := physical c2804 f2804 t2804 check2804
theorem check2816 : FifthStrict.CornerKernel.rawCheck f2816 t2816 c2816.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2816 : StrictCut c2816 := physical c2816 f2816 t2816 check2816
theorem check2864 : FifthStrict.CornerKernel.rawCheck f2864 t2864 c2864.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2864 : StrictCut c2864 := physical c2864 f2864 t2864 check2864
theorem check3235 : FifthStrict.CornerKernel.rawCheck f3235 t3235 c3235.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3235 : StrictCut c3235 := physical c3235 f3235 t3235 check3235
theorem check3236 : FifthStrict.CornerKernel.rawCheck f3236 t3236 c3236.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3236 : StrictCut c3236 := physical c3236 f3236 t3236 check3236
theorem check3243 : FifthStrict.CornerKernel.rawCheck f3243 t3243 c3243.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3243 : StrictCut c3243 := physical c3243 f3243 t3243 check3243
theorem check3250 : FifthStrict.CornerKernel.rawCheck f3250 t3250 c3250.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3250 : StrictCut c3250 := physical c3250 f3250 t3250 check3250
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2772
  · exact area2804
  · exact area2816
  · exact area2864
  · exact area3235
  · exact area3236
  · exact area3243
  · exact area3250
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0407
