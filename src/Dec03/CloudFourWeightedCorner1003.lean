import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1003
def c32913 : Cut := ⟨32913,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]⟩
def f32913 : AnnotatedLeaf := [⟨⟨24345420827634671,[2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7690518949038128,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15636301060519751,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17861732768986538,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6523620431748846,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t32913 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (1,1) .done .done))))) .done) .done)
def c33885 : Cut := ⟨33885,[(63668139768255964,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f33885 : AnnotatedLeaf := [⟨⟨13384843216539506,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2186180205386638,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨554260744329060,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨37722452688404669,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18209857183268060,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33885 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done))))
def c3507 : Cut := ⟨3507,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3507 : AnnotatedLeaf := [⟨⟨9913604884672653,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1448750930510610,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21579011737834163,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8703543509433581,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10486396536345260,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19926286439131667,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3507 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)) .done)))
def c3689 : Cut := ⟨3689,[(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3689 : AnnotatedLeaf := [⟨⟨25043599849303655,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8191328723322293,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12685341515657594,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10876860054313302,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1609456945658678,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13651006949672412,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3689 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done))
def c3891 : Cut := ⟨3891,[(0,2358079250676146),(120262041784483484,123799160660497704),(0,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(0,5439393586742556),(0,4305441243766194)]⟩
def f3891 : AnnotatedLeaf := [⟨⟨67940727517758,[0, 9, 2, 5, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨53558026631699406,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨9233821757084562,[0, 2, 5, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨108834709170975,[0, 2, 5, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6121814670790782,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨2967155541664449,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩]
def t3891 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) (.branch (1,1) .done (.branch (0,3) (.branch (0,1) .done .done) .done)))
def c6890 : Cut := ⟨6890,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6890 : AnnotatedLeaf := [⟨⟨11266044067337734,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2688320827256937,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1596639990959014,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14929444077775458,[0, 9, 8, 5, 10, 1, 3, 11, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19104812933564690,[0, 9, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22472332141034101,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6890 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) (.branch (0,0) (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done) .done)))
def c8139 : Cut := ⟨8139,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8139 : AnnotatedLeaf := [⟨⟨6861571910357394,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19820085218849995,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4108941553919051,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20511028194257117,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3233189512721500,[9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17522777647822876,[9, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩]
def t8139 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done)) .done) .done)
def c8805 : Cut := ⟨8805,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8805 : AnnotatedLeaf := [⟨⟨15231126381754952,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5599364111637736,[4, 9, 6, 2, 1, 11]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12514698264964422,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9697669460273631,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22395560827424588,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6619174991872605,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t8805 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)))) .done)
def cuts : List Cut := [c32913,c33885,c3507,c3689,c3891,c6890,c8139,c8805]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32913,t32913,c32913.box),(f33885,t33885,c33885.box),(f3507,t3507,c3507.box),(f3689,t3689,c3689.box),(f3891,t3891,c3891.box),(f6890,t6890,c6890.box),(f8139,t8139,c8139.box),(f8805,t8805,c8805.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32913 : FifthStrict.CornerKernel.rawCheck f32913 t32913 c32913.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32913 : StrictCut c32913 := physical c32913 f32913 t32913 check32913
theorem check33885 : FifthStrict.CornerKernel.rawCheck f33885 t33885 c33885.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33885 : StrictCut c33885 := physical c33885 f33885 t33885 check33885
theorem check3507 : FifthStrict.CornerKernel.rawCheck f3507 t3507 c3507.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3507 : StrictCut c3507 := physical c3507 f3507 t3507 check3507
theorem check3689 : FifthStrict.CornerKernel.rawCheck f3689 t3689 c3689.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3689 : StrictCut c3689 := physical c3689 f3689 t3689 check3689
theorem check3891 : FifthStrict.CornerKernel.rawCheck f3891 t3891 c3891.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3891 : StrictCut c3891 := physical c3891 f3891 t3891 check3891
theorem check6890 : FifthStrict.CornerKernel.rawCheck f6890 t6890 c6890.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6890 : StrictCut c6890 := physical c6890 f6890 t6890 check6890
theorem check8139 : FifthStrict.CornerKernel.rawCheck f8139 t8139 c8139.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8139 : StrictCut c8139 := physical c8139 f8139 t8139 check8139
theorem check8805 : FifthStrict.CornerKernel.rawCheck f8805 t8805 c8805.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8805 : StrictCut c8805 := physical c8805 f8805 t8805 check8805
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32913
  · exact area33885
  · exact area3507
  · exact area3689
  · exact area3891
  · exact area6890
  · exact area8139
  · exact area8805
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1003
