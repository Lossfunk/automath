import DataRow13
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
private theorem pc13_0 : (List.range' 0 64).all (pathOk row13)=true := by rfl
private theorem pc13_64 : (List.range' 64 64).all (pathOk row13)=true := by rfl
private theorem pc13_128 : (List.range' 128 64).all (pathOk row13)=true := by rfl
private theorem pc13_192 : (List.range' 192 64).all (pathOk row13)=true := by rfl
private theorem pc13_256 : (List.range' 256 64).all (pathOk row13)=true := by rfl
private theorem pc13_320 : (List.range' 320 64).all (pathOk row13)=true := by rfl
private theorem pc13_384 : (List.range' 384 64).all (pathOk row13)=true := by rfl
private theorem pc13_448 : (List.range' 448 64).all (pathOk row13)=true := by rfl
private theorem pc13_512 : (List.range' 512 64).all (pathOk row13)=true := by rfl
private theorem pc13_576 : (List.range' 576 64).all (pathOk row13)=true := by rfl
private theorem pc13_640 : (List.range' 640 64).all (pathOk row13)=true := by rfl
private theorem pc13_704 : (List.range' 704 64).all (pathOk row13)=true := by rfl
private theorem pc13_768 : (List.range' 768 64).all (pathOk row13)=true := by rfl
private theorem pc13_832 : (List.range' 832 64).all (pathOk row13)=true := by rfl
private theorem pc13_896 : (List.range' 896 64).all (pathOk row13)=true := by rfl
private theorem pc13_960 : (List.range' 960 12).all (pathOk row13)=true := by rfl
theorem checkedPath13 : ∀ i<972, (pathOk row13) i=true := by
  intro i hi
  by_cases h0 : i<64
  · exact chunk_sound pc13_0 (by omega) (by omega)
  by_cases h64 : i<128
  · exact chunk_sound pc13_64 (by omega) (by omega)
  by_cases h128 : i<192
  · exact chunk_sound pc13_128 (by omega) (by omega)
  by_cases h192 : i<256
  · exact chunk_sound pc13_192 (by omega) (by omega)
  by_cases h256 : i<320
  · exact chunk_sound pc13_256 (by omega) (by omega)
  by_cases h320 : i<384
  · exact chunk_sound pc13_320 (by omega) (by omega)
  by_cases h384 : i<448
  · exact chunk_sound pc13_384 (by omega) (by omega)
  by_cases h448 : i<512
  · exact chunk_sound pc13_448 (by omega) (by omega)
  by_cases h512 : i<576
  · exact chunk_sound pc13_512 (by omega) (by omega)
  by_cases h576 : i<640
  · exact chunk_sound pc13_576 (by omega) (by omega)
  by_cases h640 : i<704
  · exact chunk_sound pc13_640 (by omega) (by omega)
  by_cases h704 : i<768
  · exact chunk_sound pc13_704 (by omega) (by omega)
  by_cases h768 : i<832
  · exact chunk_sound pc13_768 (by omega) (by omega)
  by_cases h832 : i<896
  · exact chunk_sound pc13_832 (by omega) (by omega)
  by_cases h896 : i<960
  · exact chunk_sound pc13_896 (by omega) (by omega)
  exact chunk_sound pc13_960 (by omega) (by omega)

theorem checkedBalls13 : ∀ b≤5, getB row13 b=ball row13 b := by
  intro b hb
  interval_cases b <;> rfl

end StanleyGraph
